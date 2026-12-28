import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 66526963769429)) (leaf 1247920940039705215139034103928)) (.fork (leaf 123709085573265) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4465183)) (leaf 671)) (.fork (leaf 931005867408065628105368862776) (leaf 17044242358287)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 58219437)) (leaf 436126442177)) (.fork (leaf 44) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 4473257)) (leaf 476799378221)) (.fork (leaf 4243763) (leaf 72019286777859))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4227369)) (leaf 4407783)) (.fork (leaf 70927023349823) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 140200551833759)) (leaf 4522465)) (.fork (leaf 4555177) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 125908377215173)) (leaf 4596271)) (.fork (leaf 31339638497305) (leaf 4334095))) (.fork (.fork (leaf 70926889525313) (leaf 14844413698051)) (.fork (leaf 54303183) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 53286355050)) (leaf 70926620958785)) (.fork (leaf 92918464454791) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 70927023824991)) (leaf 970605442699177659059233914888)) (.fork (leaf 99517816021045) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 577)) (leaf 62128917192777)) (.fork (leaf 56187573) (leaf 4342033))) (.fork (.fork (leaf 122) (leaf 99513654550581)) (.fork (leaf 24740152582149) (leaf 53331750363153))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 67627817787491)) (leaf 906244044492244896076461097006)) (.fork (leaf 57662313) (leaf 442032743119))) (.fork (.fork (.fork (leaf 4325695) (leaf 1030033818471898054197563752480)) (leaf 121510062301261)) (.fork (leaf 871577492225609516479488393248) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 46173003905)) (leaf 4555235)) (.fork (leaf 137997098901619) (leaf 4260121))) (.fork (.fork (leaf 88521357598865) (leaf 4342113)) (.fork (leaf 53778831) (leaf 688339999733990172990103502854))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4489633)) (leaf 53332690001951)) (.fork (leaf 51407077454) (leaf 47245819920))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4374849)) (leaf 74225826193411)) (.fork (leaf 16079734143533146123) (leaf 4243755)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 457335431929)) (leaf 4342043)) (.fork (leaf 53008689) (leaf 97318524526737))) (.fork (.fork (leaf 55530505183301) (leaf 43488321625)) (.fork (leaf 4424161) (leaf 67627683438643))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 4292989)) (leaf 4530727)) (.fork (leaf 457201197817) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 1262776220732490710621275799678)) (leaf 4268551)) (.fork (leaf 138003407855771) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 112707257475149)) (leaf 129207851311203)) (.fork (leaf 4374813) (leaf 56335047))) (.fork (.fork (leaf 69827243728991) (leaf 88521357615255)) (.fork (leaf 62129453998121) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 123705863954585)) (leaf 4538785)) (.fork (leaf 141304224751841) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 58384681) (leaf 4571567)) (leaf 4227357)) (.fork (leaf 46734143692805) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 4358443)) (leaf 101717107974313)) (.fork (leaf 4235779) (leaf 4243757))) (.fork (.fork (leaf 4538769) (leaf 4309291)) (.fork (leaf 1064700371365736244199323451438) (leaf 55974555))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 53332287299657)) (leaf 4522491)) (.fork (leaf 64328477483107) (leaf 466194883345))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 47832447000599)) (leaf 812149115899509319876720771140)) (.fork (leaf 4391263) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 643)) (leaf 112707257376845)) (.fork (leaf 437334549187) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 56548065) (leaf 4235779)) (.fork (leaf 4391279) (leaf 40266702889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 56154801)) (leaf 124808194449539)) (.fork (leaf 1252872095844639916863203786938) (leaf 4473289))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 464584073995)) (leaf 53331750412365)) (.fork (leaf 53332287348809) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4342041)) (leaf 39035280089091)) (.fork (leaf 117111747322053) (leaf 70925010083873))) (.fork (.fork (leaf 140203773452463) (leaf 15976151900248694787)) (.fork (leaf 56531679) (leaf 135805324288227))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 72019286745091)) (leaf 35737953542169)) (.fork (leaf 44535388905489) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 435992208065) (leaf 931005867666333557036501762104)) (leaf 58384669)) (.fork (leaf 4506001) (leaf 70926621139033)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 34638307581975)) (leaf 56892171)) (.fork (leaf 4522497) (leaf 4587991))) (.fork (.fork (leaf 35738356211743) (leaf 53002939)) (.fork (leaf 58186665) (leaf 51132727140421))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 66524279136309)) (leaf 69823350956063)) (.fork (leaf 105014032031895) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 4227393) (leaf 110512261243017)) (leaf 106114751766697)) (.fork (leaf 56908557) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 34636696870927)) (leaf 70927023743073)) (.fork (leaf 1143928535577249675705230868558) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 4391269) (leaf 57731139264581)) (.fork (leaf 35736342732817) (leaf 48934106603545))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 851768033450251791294591041560)) (leaf 4260161)) (.fork (leaf 34636696870935) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 476933612333) (leaf 138003542139035)) (leaf 1064700371882249584611865968782)) (.fork (leaf 1059748007188411278803332268172) (leaf 123708011454623)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 58039191)) (leaf 123709890928845)) (.fork (leaf 52212482138) (leaf 43354087511))) (.fork (.fork (leaf 107211712913411) (leaf 62128917192783)) (.fork (leaf 68725718556749) (leaf 85222151577731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4522453)) (leaf 35736342749201)) (.fork (leaf 4571573) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 53598585) (leaf 137997098901595)) (leaf 135805190037671)) (.fork (leaf 53959077) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 85221748859011)) (leaf 4358463)) (.fork (leaf 4374789) (leaf 89619526868995))) (.fork (.fork (leaf 4374827) (leaf 123705863905425)) (.fork (leaf 138004481663099) (leaf 138004750229731))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 625)) (leaf 4456961)) (.fork (leaf 53795217) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 871577492225609516479219892256)) (leaf 41877512257)) (.fork (leaf 4432411) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 4473303)) (leaf 250)) (.fork (leaf 29138736029701) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 17043571204103) (leaf 4456919)) (.fork (leaf 668530540958600925356459376646) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4243741)) (leaf 4587989)) (.fork (leaf 461496689413) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 4325757) (leaf 51129505521691)) (leaf 463241732871)) (.fork (leaf 4497955) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 58384737)) (leaf 53332689952847)) (.fork (leaf 66527500738601) (leaf 41743278143))) (.fork (.fork (leaf 112706183635021) (leaf 18144022437911)) (.fork (leaf 68726792233005) (leaf 441898509007))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 4260159)) (leaf 87421443301511)) (.fork (leaf 137997233119323) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4456849)) (leaf 54335955)) (.fork (leaf 68727329169461) (leaf 88520417992841)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 69827109511223)) (leaf 85218258313243)) (.fork (leaf 76425118900227) (leaf 51132995575837))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 55777923)) (.fork (leaf 129208120270947) (leaf 911196409186092210183895384112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 70926621089889)) (leaf 98)) (.fork (leaf 136905775554777) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4506029) (leaf 4506057)) (leaf 54122937)) (.fork (leaf 100617059360903) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 53332287348821)) (leaf 822024830477183337389646970892)) (.fork (leaf 95115071037453) (leaf 4456873))) (.fork (.fork (leaf 99513654485029) (leaf 4325657)) (.fork (leaf 80823433846787) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 141303956299993)) (leaf 1084509830362490931464203714614)) (.fork (leaf 444985893593) (leaf 54483429))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 54499815)) (leaf 732911280207620468745741565960)) (.fork (leaf 55530505150469) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4440501)) (leaf 131407143362735)) (.fork (leaf 439213826761) (leaf 12645390409731))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 5021748)) (.fork (leaf 53331750395977) (leaf 78624276406403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 55630449)) (leaf 4260193)) (.fork (leaf 53330676293661) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 4292893) (leaf 118207768879239)) (leaf 106113677910169)) (.fork (leaf 101716972740661) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 141303956119769)) (leaf 58383297)) (.fork (leaf 45636067449) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 52228882915351)) (.fork (leaf 615) (leaf 127004935774343))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 469148033815)) (leaf 4407743)) (.fork (leaf 99509896388629) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 4587983) (leaf 103916265447477)) (leaf 57269049)) (.fork (leaf 141302345244833) (leaf 140202699579599)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 4260135)) (leaf 452368769771)) (.fork (leaf 1158785629363652716749034520660) (leaf 55810695))) (.fork (.fork (leaf 67626206978075) (leaf 96217938927759)) (.fork (leaf 4506061) (leaf 50064736314))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 76424849481731)) (leaf 965653078595662189055595044870)) (.fork (leaf 453979579121) (leaf 4374825))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 54843921)) (leaf 4473301)) (.fork (leaf 655) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 4571575)) (leaf 461765157637)) (.fork (leaf 112707257344069) (leaf 4276531))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 440690401997)) (.fork (leaf 114912858284177) (leaf 136904298930391))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 454113813233)) (leaf 106114751766673)) (.fork (leaf 647) (leaf 4407751))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 85218258296859)) (leaf 55433817)) (.fork (leaf 1223161534459014884902752075886) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 1064700371882249584611597336622)) (leaf 4456953)) (.fork (leaf 120406926319643) (leaf 54319569))) (.fork (.fork (leaf 135805190037703) (leaf 66526963769417)) (.fork (leaf 4407703) (leaf 1049828770395719859609753681960))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 119311307448473)) (leaf 4555181)) (.fork (leaf 4210971) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 4374829) (leaf 99517815234611)) (leaf 139104127393965)) (.fork (leaf 55073325) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 1247920940039705221737177874552)) (leaf 111610833232003)) (.fork (leaf 693292364427837485998026178580) (leaf 55417431))) (.fork (.fork (leaf 40132468775) (leaf 172)) (.fork (leaf 141304358772929) (leaf 70925010280481))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 673482905652448238364382052364)) (leaf 4358525)) (.fork (leaf 127008828317795) (leaf 4456897))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4276581)) (leaf 56351433)) (.fork (leaf 35737953558581) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 53762445)) (leaf 53332287332425)) (.fork (leaf 68727597867061) (leaf 472235418401))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 57731139051561)) (.fork (leaf 464718308107) (leaf 52642485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 62127843434573)) (leaf 98416693764227)) (.fork (leaf 4243837) (leaf 56711925))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 4571583)) (leaf 4456865)) (.fork (leaf 70927023611969) (leaf 114909770817673)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 15971647750865510403)) (leaf 851768033450251791294591041608)) (.fork (leaf 14844279480323) (leaf 4391245))) (.fork (.fork (leaf 17044108140551) (leaf 4522391)) (.fork (leaf 80814775779332) (leaf 92919001391241))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4440571)) (leaf 114912455172233)) (.fork (leaf 58203051) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 7129)) (leaf 4407803)) (.fork (leaf 593) (leaf 4571553)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 35736342732825)) (leaf 1109271653573455062324326301760)) (.fork (leaf 136904298930329) (leaf 120406925860891))) (.fork (.fork (leaf 4424097) (leaf 4227441)) (.fork (leaf 141304358985975) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 970595771292620742025836265480)) (leaf 443509318355)) (.fork (leaf 21441483431939) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 54696447) (leaf 66528305913909)) (leaf 136903762026697)) (.fork (leaf 4424129) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 56875785)) (leaf 55958169)) (.fork (leaf 124805644050563) (leaf 58384657))) (.fork (.fork (leaf 55531042021381) (leaf 127008828055651)) (.fork (leaf 4309361) (leaf 85214097530899))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4292891)) (leaf 114912724066449)) (.fork (leaf 464852542219) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 112705378295877)) (leaf 141304224751809)) (.fork (leaf 69827243729007) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 693292363247137775041065943048)) (leaf 18144022437905)) (.fork (leaf 631) (leaf 29140078338053))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 475322802985)) (.fork (leaf 52229017165851) (leaf 134702859460661))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 127007486189767)) (leaf 57088803)) (.fork (leaf 623) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 470893077275) (leaf 141304224768237)) (leaf 1084509830362490931463398277174)) (.fork (leaf 1030033819615609698666218127392) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 123708011454617)) (leaf 114912858317001)) (.fork (leaf 4407767) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 68725718491165)) (.fork (leaf 940910596906454227163330347068) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 53221707)) (leaf 955748349207967563039883952259)) (.fork (leaf 136905641205941) (leaf 44025258081))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 33538661785629)) (leaf 435857973953)) (.fork (leaf 85214231748619) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 106115557138605)) (leaf 4325755)) (.fork (leaf 4358441) (leaf 476665144109))) (.fork (.fork (leaf 140202833862871) (leaf 62129722466349)) (.fork (leaf 645) (leaf 119311441764563))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 14844950634499)) (leaf 693292364427837485998026178568)) (.fork (leaf 106115691372719) (leaf 56498907))) (.fork (.fork (.fork (leaf 51809779796) (leaf 56515293)) (leaf 46440415236)) (.fork (leaf 58384761) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 97318390292525)) (leaf 579)) (.fork (leaf 1005271995260933923337441165334) (leaf 53188935))) (.fork (.fork (leaf 57056031) (leaf 117110136316053)) (.fork (leaf 5014110) (leaf 1238016210762704572061983604852))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 53331750395921)) (leaf 629)) (.fork (leaf 1049843277800734667185862017064) (leaf 4424081))) (.fork (.fork (.fork (leaf 53926305) (leaf 841863304062557166928214392852)) (leaf 62128917192781)) (.fork (leaf 106114751783085) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 53332555702301)) (leaf 136901614280857)) (.fork (leaf 4260169) (leaf 99513654517813))) (.fork (.fork (leaf 54663675) (leaf 66524279119913)) (.fork (leaf 4210987) (leaf 57072417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [8] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 1163730740281207899548793618518)) (leaf 58384717)) (.fork (leaf 4276601) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4522401) (leaf 18144022454287)) (leaf 69823350956087)) (.fork (leaf 62127843385361) (leaf 112705109844037)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 105015105904783)) (leaf 53330676293649)) (.fork (leaf 140204578660475) (leaf 4522489))) (.fork (.fork (leaf 38790127635) (leaf 70927023808625)) (.fork (leaf 123709622493385) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 123709085556937)) (leaf 43432789811215)) (.fork (leaf 113811198697607) (leaf 133))) (.fork (.fork (.fork (leaf 42145980485) (leaf 1105924)) (leaf 54680061)) (.fork (leaf 140204713140347) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 23641312026627)) (leaf 52231030431771)) (.fork (leaf 128106594902153) (leaf 57252663))) (.fork (.fork (leaf 136901614280873) (leaf 69825498701855)) (.fork (leaf 4407759) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 127008828350631)) (leaf 56171187)) (.fork (leaf 53205321) (leaf 42414448713))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 135805726941411)) (leaf 53582199)) (.fork (leaf 583) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 99509359386645)) (leaf 4407799)) (.fork (leaf 4325729) (leaf 734096635537178628))) (.fork (.fork (leaf 4571561) (leaf 4538755)) (.fork (leaf 4522421) (leaf 4456951))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 105014032031887)) (leaf 120407194820635)) (.fork (leaf 575) (leaf 4440565))) (.fork (.fork (.fork (leaf 54352341) (leaf 473711993635)) (leaf 4391281)) (.fork (leaf 665) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 443777786579)) (leaf 4571537)) (.fork (leaf 4588027) (leaf 54628696190))) (.fork (.fork (leaf 57465681) (leaf 681)) (.fork (leaf 29140078370853) (leaf 124807791796355))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(monoC true 3 2 (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 57990033)) (leaf 139103322218701)) (.fork (leaf 47834058006599) (leaf 4358465))) (.fork (.fork (.fork (leaf 42817151055) (leaf 125909316690019)) (leaf 4440493)) (.fork (leaf 136901614297269) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 44535522664463)) (leaf 138004616012003)) (.fork (leaf 53330676293663) (leaf 1267728283084220669928156954752))) (.fork (.fork (leaf 129207851573347) (leaf 85221614641283)) (.fork (leaf 54532587) (leaf 53332555735117))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 114912724066501)) (leaf 123705863954577)) (.fork (leaf 4522423) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 4407727) (leaf 70926889590881)) (leaf 4522389)) (.fork (leaf 70926084153425) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 88521357615247)) (leaf 55056939)) (.fork (leaf 4456905) (leaf 5014111))) (.fork (.fork (leaf 53017886822) (leaf 1064700371882245078263190896686)) (.fork (leaf 54494462076) (leaf 4473337))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 97318390276241)) (leaf 58006419)) (.fork (leaf 4227457) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4489723) (leaf 4276569)) (leaf 1129071441495734758279361364040)) (.fork (leaf 123709085196433) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 137996964618331)) (leaf 653)) (.fork (leaf 4489725) (leaf 4440469))) (.fork (.fork (leaf 134702591025205) (leaf 1247920940039705221737177612408)) (.fork (leaf 66526426767385) (leaf 4260111))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 461630923525)) (leaf 1158785629363639204299945443412)) (.fork (leaf 48051224604) (leaf 47830433718279))) (.fork (.fork (.fork (leaf 4571543) (leaf 4489665)) (leaf 123709622067353)) (.fork (leaf 635) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 66524279119897)) (leaf 4227333)) (.fork (leaf 121509793800269) (leaf 139104933028021))) (.fork (.fork (leaf 4374801) (leaf 693292364427729395758477246472)) (.fork (leaf 1015176725534081272640691126410) (leaf 139103322218709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 443375084243)) (leaf 134705812644067)) (.fork (leaf 4292909) (leaf 4391243))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 29139004465157)) (leaf 140204444672231)) (.fork (leaf 140204578824383) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 1124114240803434059977488121926)) (leaf 4456879)) (.fork (leaf 50601672770) (leaf 64328208916533))) (.fork (.fork (leaf 4538779) (leaf 136904835915977)) (.fork (leaf 4309265) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 103915728511021)) (leaf 140202833862815)) (.fork (leaf 100617059377319) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 127005338427527)) (leaf 72018749874179)) (.fork (leaf 101716973494325) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 53025075)) (leaf 30238650343447)) (.fork (leaf 99509359501333) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 44535523156041) (leaf 18143888220177)) (.fork (leaf 4301323) (leaf 466060649233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 140202833862863)) (leaf 87420906365063)) (.fork (leaf 469013799703) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 4563499) (leaf 437468783299)) (leaf 67626341195803)) (.fork (leaf 30238247673863) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4522395)) (leaf 85214231765019)) (.fork (leaf 136905775308983) (leaf 4260217))) (.fork (.fork (leaf 49796268086) (leaf 48185458718)) (.fork (leaf 114912724033613) (leaf 70927023743041))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 136903762043093)) (leaf 4276521)) (.fork (leaf 4440475) (leaf 39192829977))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 109410601984131)) (leaf 851768033450220264447797690392)) (.fork (leaf 4424149) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 4268551)) (leaf 91819355463811)) (.fork (leaf 95117218521101) (leaf 440556167885))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 124805778268291)) (.fork (leaf 99509627953173) (leaf 55237185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 69827243663455)) (leaf 911196408632676376074215096368)) (.fork (leaf 866625127531762202371785605150) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 58384705)) (leaf 455590388467)) (.fork (leaf 4211023) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 827006209981051255601953849414)) (leaf 445254361817)) (.fork (leaf 141304358969569) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 4424185) (leaf 472369652513)) (.fork (leaf 4227373) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 92919001325703)) (leaf 136904298930377)) (.fork (leaf 55528894341157) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 56367819) (leaf 657)) (leaf 110510650499207)) (.fork (leaf 70926889525345) (leaf 48934106505287)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 812149115899509319876720754696)) (leaf 139105067163771)) (.fork (leaf 4325697) (leaf 125906229502117))) (.fork (.fork (leaf 31339772813353) (leaf 698225385127853240133640929290)) (.fork (leaf 4456887) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 87421577420827)) (leaf 69827243532351)) (.fork (leaf 673482905652448238364382035976) (leaf 4571545))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 1129071441495734758279226654792)) (leaf 125909315919971)) (.fork (leaf 4424105) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 72018481422339)) (leaf 1030033819615609697566438064160)) (.fork (leaf 53823291506) (leaf 84122371432583))) (.fork (.fork (leaf 4407791) (leaf 125907840344261)) (.fork (leaf 139100905971885) (leaf 30239321546759))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 445120127705)) (leaf 454248047345)) (.fork (leaf 1247920940039705221736103870584) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 140204577906811)) (leaf 4506063)) (.fork (leaf 57449295) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 57629541)) (leaf 56138415)) (.fork (leaf 18143888236565) (leaf 38521659407))) (.fork (.fork (leaf 4489697) (leaf 43085619283)) (.fork (leaf 54876693) (leaf 112705378295821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(incC true 9 19 5 (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 136904835670185)) (leaf 95111849811981)) (.fork (leaf 58384665) (leaf 4440451))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 120406926254107)) (leaf 727958917284696619459446849542)) (.fork (leaf 58399683) (leaf 141300197744801)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 70927023808609)) (leaf 469282267927)) (.fork (leaf 70926889607261) (leaf 58384765))) (.fork (.fork (leaf 4571523) (leaf 891386950410734484999266435112)) (.fork (leaf 1129071441495703231432567619656) (leaf 4391293))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 58384671)) (leaf 639)) (.fork (leaf 4489679) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 732911281978543932467369508872)) (leaf 4301323)) (.fork (leaf 4473315) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 5021876)) (leaf 4571547)) (.fork (leaf 57613155) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 44964896879) (leaf 139103053717709)) (.fork (leaf 99517413531813) (leaf 708149458509379421723259224078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 1084509830141125496230477217846)) (leaf 45501833335)) (.fork (leaf 4358513) (leaf 53401953))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 633)) (leaf 470758843163)) (.fork (leaf 83022322917507) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4563499)) (leaf 4399639)) (.fork (leaf 443643552467) (leaf 4456929))) (.fork (.fork (leaf 4571585) (leaf 4489627)) (.fork (leaf 434515632827) (leaf 478275953455))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 21442020302851)) (leaf 46843117578)) (.fork (leaf 4530727) (leaf 57826173))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 585)) (leaf 39033669476355)) (.fork (leaf 473846227747) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 124806046703747)) (leaf 599)) (.fork (leaf 70927023825015) (leaf 4473271))) (.fork (.fork (leaf 123709622493337) (leaf 4210983)) (.fork (leaf 57645927) (leaf 4588003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 1257824460501553204927940493436)) (leaf 52822711)) (.fork (leaf 42334217707533) (leaf 58384695))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 737863646672391243276268879882)) (leaf 69827243728959)) (.fork (leaf 112711552868493) (leaf 140204578791547)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 649)) (leaf 140200686117039)) (.fork (leaf 57105189) (leaf 136904298930389))) (.fork (.fork (leaf 450892194535) (leaf 136905641074869)) (.fork (leaf 72019286728707) (leaf 4374811))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 42334217674757)) (leaf 53332555767885)) (.fork (leaf 4571529) (leaf 55990941))) (.fork (.fork (.fork (leaf 4325659) (leaf 136904835899561)) (leaf 24740957888517)) (.fork (leaf 48934106505241) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 53332287234073)) (leaf 1049843277800734667185996464168)) (.fork (leaf 464449839883) (leaf 62127843418185))) (.fork (.fork (leaf 55614063) (leaf 141304358969537)) (.fork (leaf 457066963705) (leaf 58384753))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 107212249784323)) (leaf 4440573)) (.fork (leaf 812149115309177476872504115208) (leaf 4276553))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 89619258433539)) (leaf 87421577486363)) (.fork (leaf 935920755438411884356153589818) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 1049843277800703140339202981928)) (leaf 53942691)) (.fork (leaf 127007083520135) (leaf 24740957921293))) (.fork (.fork (leaf 138003407790235) (leaf 742796666782183246296282071052)) (.fork (leaf 4538839) (leaf 43891023967))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 2163392811492445440261135065858036871672676356)) (leaf 51944013910)) (.fork (leaf 4292907) (leaf 4243813))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 55531042086981)) (leaf 673482905652448238364382052360)) (.fork (leaf 437603017411) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 4440525)) (leaf 70926889394241)) (.fork (leaf 4506031) (leaf 4440499))) (.fork (.fork (leaf 7194383321030331514884) (leaf 1005262323854377006304043515926)) (.fork (leaf 46732801122309) (leaf 35736342749209))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 140204444672215)) (leaf 55253571)) (.fork (leaf 4276503) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 47380054034)) (leaf 473980461859)) (.fork (leaf 85214097530891) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 136904835915945)) (leaf 141304224555201)) (.fork (leaf 1079557465668652625655670014100) (leaf 470624609051))) (.fork (.fork (leaf 48453926946) (leaf 55827081)) (.fork (leaf 792339658304644129070137081888) (leaf 53385567))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4358445)) (leaf 439079592649)) (.fork (leaf 4276505) (leaf 478410187567))) (.fork (.fork (.fork (leaf 57285435) (leaf 53332287348761)) (leaf 4309293)) (.fork (leaf 4276533) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4260209)) (leaf 42336097181701)) (.fork (leaf 4432411) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 4440533) (leaf 112705109794829)) (.fork (leaf 127008023044231) (leaf 55531042054213))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 438945358537)) (leaf 136905775440087)) (.fork (leaf 1064685864255900868649226977326) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 4260137) (leaf 57432909)) (leaf 89620063739907)) (.fork (leaf 48856629288) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 55040553)) (leaf 4210959)) (.fork (leaf 58022805) (leaf 95119232573485))) (.fork (.fork (leaf 4506083) (leaf 55024167)) (.fork (leaf 122606352326811) (leaf 16084238292916330507))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 16084304263614980227)) (leaf 58384685)) (.fork (leaf 99515801968661) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 56924943)) (leaf 119311441764553)) (.fork (leaf 455456154355) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4555239)) (leaf 911196409186092209084383756336)) (.fork (leaf 110511187435657) (leaf 66528440148023))) (.fork (.fork (leaf 130307497500845) (leaf 4522493)) (.fork (leaf 4587977) (leaf 53332690001999))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 66528037642341)) (leaf 4309253)) (.fork (leaf 767577834835412069279418597398) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 1158785629363652716749034913876)) (leaf 31339772813337)) (.fork (leaf 473577759523) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4571571)) (leaf 931005867666333555936184696888)) (.fork (leaf 68727060930605) (leaf 463107498759))) (.fork (.fork (leaf 58384741) (leaf 38655893521)) (.fork (leaf 55401045) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 53328528744465)) (leaf 4325661)) (.fork (leaf 106113677861009) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 53975463)) (leaf 35736342700049)) (.fork (leaf 101716973658265) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4366867)) (leaf 4596271)) (.fork (leaf 123709085556881) (leaf 141304358985967))) (.fork (.fork (leaf 53565813) (leaf 460288582399)) (.fork (leaf 4505993) (leaf 4358523))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 46574649350)) (leaf 62129454227497)) (.fork (leaf 124802288099427) (leaf 4227345))) (.fork (.fork (.fork (leaf 55450203) (leaf 4260113)) (leaf 792339655980340863884071403552)) (.fork (leaf 130) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 48934106112023)) (leaf 99513654485013)) (.fork (leaf 641) (leaf 53328528777233))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 452771472107)) (.fork (leaf 96217938911367) (leaf 57809787))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 127005338443943)) (leaf 110512261111943)) (.fork (leaf 58384725) (leaf 451160662759))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4555257)) (leaf 96218610196615)) (.fork (leaf 4342105) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 99509896421429)) (leaf 871577492225609516479488393296)) (.fork (leaf 105015642808479) (leaf 4505987))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 53746059)) (.fork (leaf 137997233119347) (leaf 4243717))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d76585825b05012d6e58586ed050127964f28b0a96b32c2c1378b0896af0fdc5854b5581862c2a5a9c90b16152d463078b0a969f0b645854b4d8eea2c2a5a5c643037d2d262fc84ad09f61b4411c8809027a1ec441a83d700d12d1e58b8118968b1d741454afd95fa2be44a680350a1e0abc15d824d02d2193c5814b0d8e722c2c4f88b0c96832c8c58e84b70f7223d4057852312562c1a5a1cabd104218342648b370a4e0f9c5a18af9129a2bf455c824d02d22cd432782e916060fd415d83290a1e1074130811d16812d0e157836713f20aea5a0c48703a52cde3fe8ab9166d2cfe12a86e9154a2aa44014b3d837a2aec11581d296772aec59cc7fd166f21940e94b3595f2253450d8a17049a05a43278b0096672c744e289c3137a2ccc4e189bd165609ca599c90f14d609cc2d58661015d2cc647a8b2f8a4624aa596c95f137a16541394b2b963a0c6405786eb0cc2148c2d5892b14da2ca61118b0e964f159429383e713f20d9c15d4b0f91962c3c4c18985107e119c0388416961f2bdc3fa80e50e5601c441f898908cd2c9658e8b25096e02bc58789b704e52c3e2ff84b711ea148c05787b9161d2c9658e84b7015e26ec1394b238bfe2c760ef8b218f1e088c4658b1f164226144c48b1c96432c8414886bd0f1e0bc4111890f00e2290c2334b2181ca105c3fa8af7130620fc51d8a3d08ce243c2e482f10d792c7e4c3898b163b250c57b883f16371cac3fa4b19855e0d9c1f34b1787c20c6407c86d5128a150c06488af01be1f9258ac3e114de257c0188595162716ac4db827296230e9c2334b0f8b562c1c536892b08ce088c0384b0d844a016a584c8c716112c2e2e28b098da60ef2583cb07136e09ca583c5ab14d609cc4dc890e960b0f4c50986e29607285450c8b0187a62b743714aff857628544108adf07a52bf64748afb91022be64a6830695ef190c29e4af586161362579c6df09b12bc61e684d895df00e426c4aed923a1362575c61909b12ba610484d895cf13641cc81a095cb136414181a095c7136438b81a095c313643ed81a095bf136426d81a095bb13641a181a095b714d42da4ad983de16d256bc7150c72136256ac7150f321362569c71509261362568c8230e292b3e28c8714959b075438a4acb807a1c52564c9230e292b1e30f8714958b1e2438a4ac388161c52560c67b0e292afe38a84d108092af638a819308092aee38a85ad08092ae638a827508092ade38a83f908092ad638a80c708092ace38a891308092ac626c81b701a52abe26c835101a52ab626c801701a52aae26c896901a52aa638a871d067d2a9e38a8409067d2a9638a80db067d2a8e38a87e3067d2a8646e85b4953f11542da4a9d906616d254dc5290b692a6634885b4952f0df42da4a95809616d2549c3690b692a462da803705012a3e2da884b05012a362da86af05012a2e2da88bd05012a2619f80990e292a1e19f88e70e292a1619f85eb0e292a0e19f82ad0e292a0643180d294ff08a40694a7d875e034a53dc07901a529e646980d294ef17440694a7587e6034a539c0d3120e1f62538c0d305aa1f62537c0d308c61f62536c0d310761f62535c0d30a6e1f62534c0d30e420cfa533c0d3081a0cfa532c0d301ba0cfa531c0d30fd20cfa530c3170b69297e19f84b501a5297619f817b01a5296e19f889901a5296619f859301a5295e275833e94ab25ac19f4a538cde0cfa528c327067d293e3e2833e949b0cfc091800094970cfc41b800094930cfc2978000948f0cfc0f48000948b0cfc34c800094870cfc1c2800094830cfc0268000947f0cfc49b8000947b0cfc319800094770cfc17c8000947310ec0d04a37820e068251ac81b034128ce28b81a0946307440d04a2f86da0682516c921034128ae30e81a094530b9c0d04a27850e0682512c71b0341288e0d0897b09b128860d0868109b1287e19b81a0943b068445984d89437068413c84d8943306841ff84d8942f068448c84d8942b068417084d8942706843bf84d8942306843c88404941f06840a68404941b0684430840494170ee41404a09810a0a02503c5dd0501281614f828094071cf41404a018b5210124ffc271080927f6384840493f7101429d871493f3101411f871493ef068408f87d893eb068429587d893e706840f287d893e3257414049ef8502019c2da49ed8b6e0a024f5c281050a16d24f4c281080e16d24f3c281019616d24f2c3e30501278e26187d893c322a43ec49df8b4a1f624eec2690fb1276e38087d893b30fb43ec49d781761f624eac9030fb1274e49c87d893a318d43ec49cf85f61f624e6c7d90d9a034a4e5c7d90106034a4e4c5db0fb1271e3ec873b01a527163ec80f301a5270e3ec84f901a527063ec835d01a526fe3ec801f01a526f63ec895501a526ee3ec830f01a526e63ec87ad01a526de3ec84ab01a526d63ec8127000126ce3ec883d000126c614082eb0b6926be0a08280935b215c14049ab8aae0a024d4c2170501269e35b8280934b0e8414049a38002230c3ec49a1800217043ec499f80020a343ec499d891200024cdc151000126664338000932f159c0004995845a00024c9c6c5000126460008815067d263e0008511067d26360008781067d262e0008849067d2626000854b067d261e0008397067d26160008065067d260e00088bb067d) (q (ReplayFast.packedGroup 6 0xadc0274cd7957e2cf44108cd7142628546748cd507ce0ba42938c6e99e32cec2644cd78ee622b459e84a513f2335c60b82e918df2cec6374cd595ca2b9c37182bb10421e9c34783c919a933be4b18ae319db10cc3718ceb8f4e0f22674c4a5049a0abc1b382ba99cf305c2b2841d065218341fa84c905d21ff466b86c298d313946344c67832e319a64ccc9900312bf657e859a968309145a04c9b993609b257fcaff090d2c062528b00999f333c4094ce591f6258c15d4ce38516338628d86b499bf2f2c56d8b09102e31141598cdd8672145266dc4510005322632b845b191128b6600865b145a071266cc9e7136e2f4c4c2898307b2245c3d985510e21335e5708ae707a60aec41085810d1e3356219896311f5334e3d883d699a3125439f4ccf8dc61e9c36e4ccd817a332e095834099932fd463a4cc786721822656ca1915c22b9457383d30dc632b44104cc5894a0f242c087a71605330e2198b01879216043d38b00998324bc11581d297df2fbc34e4cbf8672236260bcc17057532f637a875899770a9c3304cb9827a01a424a82510846195a63bcc77057532de24a8422996b1d443534cb38cae3222658c87b065d32be1338904995b3044293858107ce10cc3334cab8d1e1b0a654c3e70a4d31265a08245128a150c62480c8994f311c4574ca59796205a588cba9162131b657e859b18d9328e1ac829c99430a9c096805f0af1327e096805f10f53276484893c993725bc64cc297029e2bfe57f8afd04c1325e227870a990b029c3d88c85101132566018586992704442118c918cae1b9263ecc7d0af1323e32b8389191b15d42114c8b96721f2c01d4c8984a201a2643c36715f60282642c57510e6108c09e86571902094414480689907130431d4c81923e2c2c30d4c7f8e1e1dea63ec05f0fca04b439184d307f531ee1fd812d00bd31e61ac815298ef2b8457383d31633208457c8b190a4d31d65348aa9155e0692639c8af18e31b540648543128931be264890895ff078c08e8aff07cd31b61bd852715fe1bd2635cad506a931a62d78c67922a07f432283c1168131964a1883e98c727e415d4c6190121ec262fc4c1034531765d4819c98b708f462cc7e503561c8c3e84c5598aa260c41f8417164a10b436a89450a86032445780df0fc92ace510839c956b2eac55a8ab3065a19d416789010eda144c5cf8a5914ba2a4a595cb1d165619844878a6b0b55294e26b8a5304f9315e4d28bd5060627560ae89d50475315657b87f501ca2c9421686d5128a150c06488af01be1f92629cb23121d314636a87e5128a313e06f8543115e0322626ca3b08cd312e29186eb04e531264578c4781be1f92614cc29130131165fb8289106a2e9409b4c3b868230ec0ca4c4397aa0ea411d4b11978a1f5258fc98d16222c7a620cb8f05261ce41c74b078632189c1bb852311ea1bac3308b06987f15fc3ea4c3d9482291c5874c3b914e06c261cca6115b6104c16f8766986f0ce44c04c358ea223da619c359078530c626084e2985f0b4c616c751039d30ae3048c2986720042613c981184b0ce44b94b31936e26e42d5890f0cc22cc2611c8f50a45308607c8319163a1bac25b86610a4610b42d5818f137e28fc4878b0f164724ac1114b418a0a2d04405817d16452d065a0818f0446307e51f8a45161d2bfe4108adf15c62bfc60886e31426286460e4aff8cce10cc1268581055e0d9c57f4c1d87a60aec57c8c1b855e0d9a60ccc110dc5305e12682af06ce0f9c1bd852711f620844b18adf182b10cc2c083d29827075c05387b110121b4449e89090992159459b841d06520fd41c485750846195c3728111051530464a6864e95f32be40b44afb95f6026a607c7b916452c760578b1c964320bc5904c0d8c8621da605c08f11c130262f182a4980f1d042134c058a02071a601c363005930064ad865c97ff0c543db4bfd896605e25fdc8970b212fe612a86e897ef0f740564bf591e217ea5f9c2bf0ec12fc6223811297df0dcc0204bed924e188a5f5c2ed0f152fa623e814297cf21642ac4be5843a1ae25f1c3a500d92f8607187f097bf139c0da4bdd869a004a5edc9670cd52f6619187c097af12f40c14bd59142167a5e9c2630df52c260bf8b0897a3165c5844bcf84ba2c225e6c6f316112f2e58483bb0b692a865508b08979313f45844bc783862c225e2c35f16112f0e0148b08978319645844bbf86262c225dec4b116112eee0ba8b0897730a3c5844b0b96121c945854bb796121fb45854bb5961206cc5854bb396120d2c5854bb1961225945854baf961219a45854bad96120c845854bab96121b6c2da4ba996120f1c2da4ba78c8601aa5d2c5bd16112e8e321882c9743190c2904b9f8c86117419f4b9d8d162c2a5cdc37916152e660238b0a972f24b45854b958c562c2a5c9c2f516152e46585802f050127c64f88b0a971f2c2c32f8280971b23cc5854b8b8bfa2c2a5c4c2c116152e1e3b18b0a970b11245854b83822a2c2a5c0c82916152dfe28f8b0a96fb076c5854b7b86ea2c2a5bccb090cda2c2a5bbcb09064a2c2a5bac7c316152dce58584bf16112dc6585818516112dbe58588a316112db658585a116112dae585826516112da658586fd16112d9e58483eb16152d9658580b716112d8e58588ff16112d8658582cb16112d7e58589351611) (ReplayFast.packedGroup 6 0x1f9439184d307f604b402f85790e8a2cb4174811907c20c6407c8d8b0aaa29341458a97152a1f9458b87230d6a2154269851b0e3e0fec053812d0f62017c404887b065e2e0c54a81310da224f448484c9167631b46bd875895f7362c5118909162e132442a8b3b0e3e31b43ac81c11ac5318e57188211b161554526828b147e29145878a49152e2a5454c8ae518160a6c6c0891b067a1a1c6ba86110fca35a4391811909a60f8458b83fb06321ad442a812d01f2146c38f805f014e2e3c2bc887b0f621d14197880912be2cb45c186d10b2a0ba402d893d1212132459d8c6304e631b429389d30eb20f9c57d80a1103e283c5c98d329b0329341458a3f148a2c3c5248d6f19ae3604571882113f233a45728a231b062cec4fc8cee9b0713241748cd71ae224f43bb86d10796202423587b1014e2934145851b0d6a28fc3f28d5b189231a438f832f073e2e0c4f28d49128e360c3474d81927a18443688d69101204643d880a70a361ad458b4d6f93f20aec526828b147e2b8c6c38d6f0d6a10cc28d8963014e23ec3d88b3d101222b43688b038ee624f26c1c6f5087e1d626bacd8b0aaa2a5c54a8ae50262246c3eb8d75123629341458a97152a360c59d8c6d02ce1d626c1c4c91b062934145860d071215d421186570dca04442aa8ae5148a2924627890f147e2c3c111892b0a46246c0988a97152a1f94581872309a60fec096805f1b0221ec19789e50572251a6c0c0f91b01360e0508d83127a1b4440487b1014e146c35a8d849aeb1f9439184d307f604b402f8d75147e2ccc6c380f919622b8c526828b0d6a146c05387b110121b4449e8773115a2cf447d8d0317063622681c71f10aa2ce450e8b351b120aec5c58d029aeb0ba46b884c913f22b8c59d8c6d163220843ac8527140a35d26b8ca4d051635c46c24d8b949a0a2c59c8111142e28743728b190cae2cec6b34d759aea0f9a6c4cd8909922cec6368d7b0eb136264f28d8301420ae44a34d85947e29145878223149229341458c4f121e24ac2918ae50fca3614526828b147e36026c3cb330fca361663980f89b072b945718773121222b41748b3d143a2cd447d82bb0bda258a6c0cb3305d2242449e86d110121ec4053851b1ab61ad438f8c491af20cba6bfc6d1101135f64f281fe941f2c645068a0f12922c0e5c58b87065e1c7c42a8c4895f72bec2f6836716060aea6bdc9e5087e251a6bccb8f1706016c6bbc3a91aa135d659d8c6d0eb213bc4fc881f190f321c15d4d73938e35ac1748d718d6a242428d893d18c3029c3688c60989f2b944dc89c5163e1f94174885d1212189c49e85230da2354440480f90f621b540538c4e967b2cf434788209aab18341c485750846195c3728ae5131e0a2c088818f0aaa315435a851b014e1ec440486d1127a24241748b331aaa1f926b7ca1714362c026b6c43d16ce17ca69fcbe11a7d35ae4dd8d5101f21b544a28543019222bc06f87e49ad3010c2408149163e0ddc4874b378aca107419480c103e2056c15080270b1e20943ae86e50516195c59b8d67884613242ba860d0711304e4848c130992215459d8c55031d359607284170fea20fc4c18af69ac727e46b0cc171abf2c6460c4b39949a2aec683828b065204443728657084615d41c4860d07ea13241748cad167133166628ce89abb1b041c54d5b83ae215462a818f149a351c1458d598a3608526abc9fb17c22d6c4a3812f11d61ffc33b8b4b16e61f326aac723054e354e2698c7b98f615e252acbed127629542994d5186321bac1394c4f8a36251435a8c4e9a9f2a9c5518adb0b8e1d9a60dca1d166a306c15d4d4d83ae15526a5ca4118aa063a6a4ca4d167a0a2c456836f05ae17e431e84ad011613ea597ca7314e229bc18c8b07166221741398b1f0dd62cbc4874b0580c22da43cf4c1195ca2b841268af918222c12639c0df18e5351e63487e49a8b11441a44b2b963a12dc07c842d160e063c42e8a3f148a292458f8c2113962caa6a1c0570bca08ba6a0c9a70b961e7269fc78d162134f62008bb5116934e65f38b8f1a7134ee3a985b9021134e63fb8b850a7d34de5ed8108996b32d40e74d3590aa1c7a699cc0b156628143ac4d31849a17b2697c1710f4a22da696c41d15fe2adc0e94d2b95462a940f64d2982c6238a693cbe715420d942664c8f86721f4a5a2c2e9193607c40ad82a1004e163c4128b450dca2d0c6474b1995ba2b8c1e98b19057534962168c0f0b55348e41a8ba506761a140018341059e240413388a701ae073c3cd80bd190202240f68bf502d631d2690c0230b7624ea68fccef1426305a66ac17119a932b657388210a4e32b41f34c9f87f6327c1974d1d86b202a2656cae5195a284c50a8d1b8dc60aec6088c7786ce09341574cd78ee6335c4564cad995a31da68cc8351909345e21983c90b021e9c5824d158d1e08aa689c6d101e934461588007143d343e3fe84c89a1b2f446224d0b95aa2b5c2b44d0995462a9434d4cef99d20f9c1bd852711f6208467782ba9607093457c8c111605341e55d841d15fe074a682cbf712f9340e4b185ed014134064b180b099ff13040d34cfd88f61c7a67dcb370991324e2ba8c93051533e660386d899ef15d439f8210995332a44104cf58fca1c8c2694cf381420f4c57c85ec98c70dec47d896318c531be1b2805c99ab))) (q (q (ReplayFast.packedGroup 6 0x13a6d6cbed0a65263e4c784149b5730244a44da9951202ca6d3cbe3043d36965f181449b4730242d94da19812033a6cfcbdd12c136765ee831c9b3730044ac4d9997b604226cbcbdb0569365660081c49b27300427f4d9198020d826c7cc090601363660486489b132fb40434d0397da236a658cbed046d36165bc87bc99df302c3494d839802196a599cc01005535d65ea823a95f72fb42b84b2d97da1b3a631c9fb0f99311e5ea8874967b272c3e34d7397aa15da627cbd502b92cd65f8889a9ae32fc43784af997aa065266cca2312a12cbe5c78b2e9aef27c40f54d7d97c235f2684cbed1a1134ae5f68d2a96232f845884b0d97ce2c32640cbf7190134f66048d3c974f298c5d34b4b96b62d2a559cb9115652c166048b049adb2f6c6b64d3f953a34fa673c9f919cd35e6589838c96032fb41e2819111b52cee4f28b89128d354e09e887310113286228857a965f2f9c02d82410a7d2c9e5d28b269aa32c7c2918a4d1aa20a9c0c74b1597c61d7a670cbe30889359e63986b50fca075c28d85551ace338458a8723044604642698b2f07f632840c74c3f97522f841108c3e984b30943e94b158fca2c543918d530e89341e68383290c1a0fd426482e9195a2cea6a4c3390dcd359607380ed021131965cf83590ed926265f880fc989b17241488417189a26244c28c64989b31346b24d298e1e1dec1c98d2898db009c1508c1182b634b60f88c9b993603041948d2d055e304420e8c6d0ac931a663487e499af0ca41fa4c738fca31cc5944ce98c7a35ee0458b4589f6351e25685f916372c6c1cf8d46966f04fc62acc55166e35845a24c6d9ac20ba262accad166d2c6e01f86b506de2c6a609cc130d6a146c525828a9827304c51e8c54982729240c74b1b9a960a2a662c667198a10ca670cc3d05152c8e5918ce116352c8e523828a96372c6c51d8c54963729140c74af796362bda6b5cd5b1ad6148a6adcd5b164626444c28c749ab72634589890e98eb250c5874d67949a0a2a6a5ca4d1a952c4e5898d6701a621bc19f4d679ace1f643d780d29acf0004446833e96272c4c6b380010b120cfa6b3c7d90622034a589c0d302b20cfa610cc0904f52c7e61e82231496291c313892b10ba2c7c4874b25948235945928a4d085a063a593cbf715522a8c0908bd10f0934b620e8d2d164e208264bc5bf0669358650e8a1b142e3582598cc0b0d952c7658e8272981f296c52e8568960f27ec5ad8b69160d2cae07c831907c204645958c0f04e6291451f8b0f044629244dc890f12560c6459883e10a4a325a607c18f085a303c2d589b704e52ca607c831907c204645398b29147e063c5398a7114de10b46108c0f16252ca65978b28967329341458b390222285c50d86e51ace358c59d4d679ace195a633c0df18cd2fd65fa87dd18e935a65028653103e13ba699c9f713e6281c2678484962f24ac2ae4b078f9a2d9c0d48b4b094e0a62624c8eb0d6227b26c5c84108d60ac41e582350eee07e402d89d713a22722507c54708d5360654b8a9515322b945718a23104236045228a95141e362c3f280df115e03242a189450daa312407c832f160e2c5c42e8b1e962f28fc5228b0f04462924487892b0a4623d46c58b17089e2a5c356813108de246c5078d330e3e2b946c382e9153235a43088a950fca356c06f80a7115e1ec406488090a861b444a2893d0daa304c07c8c6d0cc21d646bd8b890e1620c42d589a902ce27526c0c9f91ade360415d8ce905d2335c49e86d110121ec40538a3f1a8e356c1cf871f1a921a3c47d86f512c61d6421981c1160134ce54c8a49148a28fc5878d690c22088c54b8a95171e34cc3f28c4901be0cbc45789e5170603242a189450daa03e4583885d163e243c49585231af235dc6b58a250a8a26a43ce823b13da265444986a319b23542699cae5147e361c1748a49148a2c3c6b4861115c6208456e83d31a662be426482af1ae231241978b83166a2b945228a4d05162924627890f147e2c3c111892b0a4635cc59e86d5128a150c0648c47115d2cf607c8d7718920cbc4f289470a8a0d4c2bb823b132a2cf259ac7591a8e0e7c6a4868f0dea0d9c4fc82ba967b26943514d8b947e04c46c58555149a0a2c54b8a9515ca2b8c35a88550a361c7c05387b110121b4449e8773115a1f9459e872309a60fec096805f166a293414586b50a36029c3d888090da224f454b8d8b10aa1c7c48484c9167631b43ac8d330382293414586b50a36029c3d888090da224f448484c9167631b43ac8d33140a341c19483f5071215d439f8a95152e246c54c8a49148a28fc5878c01141e35a43088c631b161554526828b0d6a146c05387b110121b4449e87e50e46134c1fd812d00be15e43a2895f10aa1c7c5c78ae507c22cb42ca831905d203e457d887b065e2e0c02d83a904e5318e6c585550fca1c8c26983fb025a017c42a871f171e1a1c3eb813118c6088c5448a851aea30245998b3b18da1d645c18d7a96670cbc5a0887b128a03e42a18b07019221743e88b1f121e24ac291844f1aee0e3c02d8be516d22ddc5c28b7b15661c2c0d58bfd059a040422280a9059e0e440cd8d3d180613bc5f9809700ba20ac1084b3585d2287459a8b3305760abc07c836710f61bd4197875913ca2e0c21f89469a672cec5118d62941f362c2aa8ae50232) (ReplayFast.packedGroup 6 0x307c2aa8b1719ea356463d874512bd3c666298c1e9e2f26f46f18c4a9e2b2f047644d51937a3542789cebd189530364e389c51af21a8c0fb8c0c9e23286c50b84a51985348e69189c5138626f475e8cbb14da29ac63a8c4b18a5348e4de8b1c97ef2fb45fb8d22981b250c02c8c0c9bbf0164233883f121e0ddc6ef4af780b2119c41f861100862bda66ac47f17da3352621c9a71885318e5ae86c10016318a787c9e70d8216c448b4f0d96ba151c4ba8c629e172d7c2a386950c5d3c264f380c50332245a783c9e711be22c448b4da989be227c6d44f0593ce17c41fe89169e072d742a8867718c53c065af8551070218ba77fc9e70aa21c4448b4ca594421d4421b8ca49b0b1d443318d849dfb1d4437b8da89df72d740d48c629df32d740cf8c629def279c13b89169deb288404e8ca49de728842f78ca49a671b5c4d68d3298772a745f08bc714c22ea45ea862508da201c61d827c9a5f2ea45f0847f1a5d337e51085c719bd3bc65328bd905793bbe5328bd90bed3bb65f58aa502dd3bae5528beb11153ba660284609dcf27945f086a89dcb27945f0894698832f9c6204ee393422f4c1ec4bef93ee2fba770cbe5012126ce5ec89b30fc13b7e5c78be70d493b765c78be700b53b6e5c78be7071d3b664f28be1128d3b5e4f28be10a893b565c78be703f13b4e5c78be70a7d3b465ef80fa9d9f2f7c2834ecd97ce2a842664ecb97ca07d2635cc0518d53b265d48be10fa931765f08c5c9d8f2ea45f088b694a72f845d48a529d8b2f845d4827c9d872f845d484d69d830164233883f0c4e377a5d3cb590ea21acc5d34ebf96b2154c5d34b378fca06ac59b85bf0cfd319e3f28c670355325e3f28b37192d31fe1978c7f0726126a5a0c32f168203242a14cbb831e32ec2d54d259a4a063a694cd29031d3af60c782a706313aee0c7842d096d3ae60d587eb0fa13ade139870b0b2a113a590c2730e161bac5904d5984e6165408c4d01857634043ac4c7798ee0aea6a3c2bb063e0b1a6bdc2e908ee35ec484805299330ba401d8c9907e9335e174841d19ad327664e82e899d333a416b82e899a304f41088d2d19a12d165a28239027932de09e8d2d196d304660885df0421344e1088d131a8d31b6145806918da22440884c6985161c7c6ac8c6899230a2c64881109d6b16ac07c86609d6700c42d54ccf999e0f4a675c0a10dc633ac3a74d319a62028264dcc9b0a7211da758c69f08ed334e0348cd3163534564108d1503a52bf6410875915fa149a655ccab10413abe410804900f53ab643281d295ff2bfc0e94eab807610743384c5580761ff43e54cfd98aa33f24f6c6c10a9e27b25a5c6c1083e2d2a754c6c107593a9e360877c96eb151c1a78b749d4b151c0758b4a9d47151c1014ea18a8e008274fc54712653a762a386369d37151c04a4e998a8e093a74bc547041d2ba6095878315d13a5609588ef021d2b0609584e115812a4e095843515253a4e095897e9d2311440d78ac09d1f11440828a92973f114437f8b9e9d1b114417b4e8b88a20f7a744c45107c93a1e19c834715813a1619c80b9173d3a0e19c87189d03031409a89ec939303143cb89c89aef03141688d769cff031414c8b4a9cfb03144884e7b818a185273cc0c503e5287e46f87df143d39de46f884f13d92ace46f8475156539d646f82269ce7237c3094e7191be0b725dcc4df04322ee253ac4df098e29d2737c4df030e2e7a736c4df121939ae26f874c9cd3137c0b94e6789be095a732c4df1129398e26f893099b30d6400d8cd89cc30d642a68ae89cbf0d64220810e9cbb0d643828a74931f0d64394898e9cb70d642514e5986b206ea72bc35901ad39561ac86549ca70d642324e5186b20f52727c5f1046a2722726c5f10635392e2f884ae9c9317c42f34e478aa200545ba4e458aa208345594e438aa220e46bb4e418aa21ffc5a54e3f8e1609641624e3d8e160f842274e3b8e1623d45904b17921e18441bb8148989b243c3088b17189938e63a8884d15d138de3a8800f158138d63a888c5177138ce3a88513152538c63a8826b14e938be3a88607173d38b63c38ab29c5721445594e2982722aca713c6871565389606c8a1e9c47137450f4e21841627b270fc39b13d9387623789ec967b211c59e4e1b824a35da70cc45f1aed385e3b78d769c2b14c46bb4e138a9235da708c86d1391383e0ab89c89c1b12444e44e0b8e662d2a704c4f31695381e0318b4a9c0b04cc5744e0385c62ba2700c47115d137fe051810e9bfb1f9c5604dfb87462ee26fcc18b14e937de2d38a749beb22ac53a4df380de263a6f8c5a3173d37be3df88fa9bdb24bc3614deb837a22b26f4c7b1014d379e20783349bcb1fac2694de381f20c626f0c3e102312d064a28b4095ef120457b4ddf90ba2bde1d38af69aaf2c1c6ab4b3b97c22cea690cbed1a4134ee5ed8d3a9a832f546a049d597aa2752637cc0118dd3776600805c97e32fc41544ddb97e21d1a6eccbdb11d9375e5ee86649bab2fec2464dd397f615aa6e8cbfb10d1373e5ea879c9b9b2f7425d4dcb97ba00ca5f1cbe3104d37265f1851c9b8f2f6c3a94dc59812127a6e1cbf708e5370660487129b7f2fdc3c24dbd97ee04da6ddcbf705c936e65ed808897f32fe44014db797f203ba6dacbed070d36ce5f6893a9b632fb40f64daf97da)) (q (ReplayFast.packedGroup 6 0x346a6f3ccfb0c1a0e246468bfb15522a8c6f381d71bd235fc8068a6f14ee078453e8c9d1e8603b44a78f471fda3ac2806cde703ae37a46bf8cfb0c1a0e246468fbd1a2a27e46728f33193a2b845728d17149a379c0eb8de91afe33ec3068389191a3ccc64e8c971a522b945708aad200e3ef468a89f919ca2fec58f8aa9154629048068c4b1d663bbc5268de703ae37a46bf8cfb0c1a0e246468f33193a325c6948b1f201a312c759891b13f2402479c8c7b1f7a34545098fb104be3e742148c4119793bbe60c8c151dde33f412f8fff01da253c03f8d531d6239a46984eef95ca2b843018ff69f6329346bf8cfb0c1a0e246468f33193a325c6948ae1155a3ef468a89f919ca2fec58f8aa9154629047ff80ed129e01fc6a98eb119e639a6640843906d639a46518fb1167e0aac777500d949a379c0eb8de91afe33ec3068389191a3ccc64e8c971a52401c7de8d1513f2339458f900b19fa097c7ff8b4d1ff9402e5728ae11ff540265728ae11803400463b4de799f615548038d7f1bd229342aa8de71a5233ec5fd8b1f14962aa45238aa31ace300408d825f1ffe03b47a38c8114ea10e2600c555149a33ec58f8c0114ee078453e8fef1e3930066b38cfb1a963cec6008bfb154a292c5548a47154637d472e8caf039a0dac6eb8c81022e3d1c27a8f9508da36c2800d00118393ce658f8c23149a4012803d00714de3ce464e5007963e308c5268cf518f6401665d89b71efd400e6798d312003284c60c4fff92be3adc71e89b71d653ff64d788fd1c253fee7fa891b135e23f47098b671db93fe605a8e1313d6389a7fbcff51172246c59989e31db53fd627b830d1fe7306460a4ff18e7231044f18b329e3b3c7471e4fef9a963cec6b38bfb15522a8c076894f1e8e35ec7f6cc811fd72cfc7f4cca306d53f9e6f48c8d17f62aa45518cc719ba32046a984f5100232cc7f18c869ac72af47e08ca9198a246c5978edd0382358a7f2caa5154636d42268dac9fc72a945518625100e36d27f0c131141e3f5c3bb8edc9fbf30bc6d84fdd935227527edc8d116653f666668ec49faf129427b830d19853f5665284d51b413f4e67d84f7061a358a630cc6103ad3f4663d8ebc9f9f26a44ea4fcd949630f45208af7962e261c4c5898d15ed3f2e0068f5c9f932d3c7dc4fc7908634aa7e2cebd19ea31ea612ca971786203c2eb8c21184a3e8a55ccab91ea134ae6578e8b154a2a8c5208d2b1f8736b41618ba29a9b31ec6f48d4d19e93d1e5a183891a962d146a98f4719393f067de8ab91d5a31527dfc3d109dd3ef66a58b0319d235fc7a34fbb9612370a7dcc4cf1c0d34566f58ab9157a34527dbcdd91d321dda7dac24b1d853ece78b8c71166e316463d85551672348a7d8caa9154a36da7d7ca6d14d638ba4e2cf2312be27144e189bd16423acc5368a6b18ea3adc6294fad96a2371a7d5c9f9163215927d4cd610ac93e9e30184f71c4d3e965e38ec29f47125c7664fa190fe3b0a7cfc9bd138632ec58e4f9d99fa33d27cdca6f1cc12a4e54981b09f33378c7cc8c4d1c7a23346254f999d7638ec4668b1c9f2f1eac0e08d5e9f2b334c6bf860d193a0e246b38c8d19653e4e4d2896d13a93e4665d8b1c969313a442182891b6232043aa8cc899733aec58e4d2d9a5a06b433c8cb896372d2458d4f8f85fe2c527c6cebd16413e2e6728caa9f13354c6694f878b8636427c2cb851b313e0e5c18ed69f033c1403b8c489bcb379463d8f7f9d7a312a7beca071c393dee6f183a918953de620c83a91eef3acc6254f6f9d7a3dba7baca951ee72f1c5294f719a4a3aec4db8b1c9edf2c847b38e3a9edb2a645e38c3e9ed737844af8eb3136e35627b4c9871316250c7604f67936e32ea674cb0319d235fc6f48d669ecb207c77c4f639236282c30184831c4e2da476e4ab38b3a2aca7b0cca716813d7e5ce8ef89ebb26b47adcb571c0d341e3068d071ac233c27acca89150a04046704f5786b6389a68bc4a51a2d3d567a48f4d1ea6358464e4f5395763d4657f8eaa9e9f329c6384c4d947e356c626898713163b027a6cc5515763ab27a5cdeb15762afc68a4f49947e2c0c6748d7f1b0e3d1e6f48f3a9adf2aec55f891b1ade27e46748deb1e8e339468a4f479236129473e8c151a6200745c98e2c9e8b2aec55f8deb1e8234525fcc75517f13d0e6488b1f1e46257c4de8eb69bdb3d0450e8a1b142e37b46558d4715be2b8c6674f419e2228746724f3f9e46257c4e289bd1e7e3adc6264f3f9d7a26f45904f1993e627d46ca86891b253cf64fb89f3140e121278bc9c513863c5c79e89bd163a29ac4e28ebb1e2e3c6279ecc4d1a493cee0eb8ce30aaa3ce663e8d509e6f2c7c6268e369e6b32f463b8f299e523072799c9bd163a3c8c4e289c31d66312c58f8c4d192232ec798c55518f93cbe79189c31d6638ec71e8cbb163e3c7e63d8c911e3d3cb650d8a171e5734c46798f2995ba3062626ca491e313c9e67e8cf518f626f478b8c71194e34d459c8f129e4b3c8c4e289c3137a3c9479389c5137a29ac0f08525189a3c6c67e8f1d18953c9e12f8eb31896290a792cf23138626f47928f2312be27144de8a6b02363adc6264a43989a290c30886270291290e51e8a43161d3c967598b209e47325c3a28d2918f63c8659c8f1f8aaa33d278ecc7d1d793c6e4e289bd1672) (ReplayFast.packedGroup 6 0x3f9c35686a1127e33146fb8e73195231ec75e8f39143e38f44188fc11fae3b745b388fd1c85287e73989bd169a2e147218edd165e289c50f4b3b957a32a47de8d1519ca31ec6fb891b16762c3457e4b3b96ee2e1c5c18c8718fe201c54a892916753e5e7cb8edca03b32045fe8feca037403c4fc90151f7a34546728b1f149a3dfc63d8df70d5a257c6ac8aef1f9940666dc8b0b1b4130966b08cad19392bbe4d48d74a02b293464b8d289aa337a464e8d7e9f9f3f3c6a88c7b2027075c2aa8cf49f9f3ef468a89f919ca354463d8df711722fec58f8de91afe3f3c6a88c7b1f3a403c7de8d1513f2339463d8df71bd2404c7e686ad1fce403c7de8d1513f2339463d8df71bd2404c7e68a4d19f6325c694895f195a2af465486ad163e312c80a8ab9184a2bba7e7c60d200e3f3c1c48cfd13ea26f44f98d611e4632344af8f3314f629dc53e85250ed23adc7e0894f00fe2ccc7588f2d18162cfc5e186c919fe2a5c7664fcf9bd235fc7de8d15201e27e46728d5118f637dc58f8a4d193a29bc64b8d2912be3f3c5268c971a523ef468a900f13f2339463d8df70d5a26dc7598de11fce3f327e7cc4b1ab23acc7e686ad1f9d30962928c251d6e2f0c03f8c8695df293464b8d291fba3aca612ca4d192e34a44af8b43071235fc5fd8b1f15522a8c53d8a7714fa149475b80ed129e01fc6a98eb1190e2cfc5e886c90bb233fc6168c81184a2bbc54b8ecc984b2af46128e38a02f26845258a41137e07646ef5015949a325c69487691fba3aca809ca4d13f233ec64b8d2912be32b45a18389157a32a46bf8bfb15522a8c6f08d59136e3acc53d8a7714fa14943b48e3f157203b44a7807f1aa63ac46438b3f17862f4454b8c250d92176467f8c2d1c723b345778c809e3b12a41ad88051e552cee5528aa31fb236d26fbcfbd1a2a2af46628f41195233d467d855503ae37a46bf8c9d1fdf2b845728d169aa3403c6a58b1f149a2af46a88ebd1efe3ce46f08a6f14ee29f47e689a71fde403c5268ebd1bc23f3458f8f7f0d5a3f9a7f7ccc5195233ec64e8d7f1bd2075c69a85250ed238f47e08b4d1fde2ff4721893f1fcf269c6ba500f93f229348078abd1952325c6948cad16860e246b08b1f18ee3f9c58c8c1d183237dc63d8cf50aaa075c6f48d7f193a2cec8078d61195a2af46548fe718ee2c6460c8df718f633d42aa81d71bd235fc64e8a4d192e34a458f8ff91e3a403c6b08cad157a32a47f38c1d18ee2c6460c8df718f633d42aa81d71bd235fc64e8fd316860e2466288b912363a246a980d5166628e476d4b3b9f3a046c12f81811ffe2ae40768e891aa5353e503841a9d1329846f48d7f16860e246468bfb14962aa45238aa30b8e320440c843906d63a2453a8ca31a9e29dc53e846d167e32cc1848eb09ff32af46548c7716323064662891b170a2cba61cca4b148e2a9c551845318723a246fa4df7957a32a4662891b163e29347bf8f391bce114c08d8df7170a2cba6fbcb4d1a9633f469a81d71bd235fc8038ffd15713f9e55e900f195231dc6628cad1ac2284c60c8fe315fa3f9c5028c7b1a962c7c5268f7f1e72114c08d8cfd1a6a075c6f48d7f200e2ae405a8b991ead3f9e5268c971a522d0c1c48bfb163e292c5238cf51f3a155408d825f0302075c6fc8fff1bd23a4c6bf8c9d157203b44a7807f1aa63ac46438bd1101e2f0c2eb8c209a372cfc7584fe3957a32a4662891b1fc62ff47a38edd16d2282c7134fe3957a32a4662891b195a358458f8a4d1fc60ccc68d8a4d192e34a44af8cc512362d0c1c48b1f1496291c6f48d7f193a2ae427b8edd16d22d9c5c18b851bce31fc7f38df703c23fe475b4d1b83ae155467a8c7b1efe379c5a68b851dba289c4d78e129fc72af46548c77142630645268c971a52331448d8cad16860e245fd8b1f14962aa45238aa31fc6346c5268c971a52257c5a18389198a246c58f8a4b148e13dc76e8b6717062e146f38c7b18fe33d42aa81d71fce37dc0f08ffd1d6d346e55c859908a63ce472e8fff18f60dac1c88b8519ea320476e85551816075c6ee8de903ba35fc6a987a91d613f8e55e8ca9198a246c6568d61163e293464e8d7f1bd2075c2aa8cf518f63af47bf8f3903c238f45c28b4d1dba289c4d78e129fcb16747f64f47957a32a463b8f9715f93c7655c90118b32114c7ff4de7963e293475e8f3903c238f2807cfbd1a2a2c7c5268cfb13f218346728389191a403c67d860d071232346f38aab2022379c5fe8aab1a962c7c5268a7703c229f408d8f1d19f63ef468a9007193a33f44fa8c1b1e8222e4599873919793c766bf8de903ae155469a8f1d1bd2075c2aa8d4b1e763ef468a89f919ca33ec5fd8b25170a03b446b894f00fe3d1c7ca8d7b167e02042ec83b7195e30b47498fe518063f8c7de8d1519ca246c68d8edd09ee0c347954fe3894a34c467a8fe31a36327c16d8ea7167540467998f39193a31ec6bf8de903ae155467a500f9f8216640c084531e663ce463d8c971f3a34a47ff8cf5170a15540eb8de91afe32745708ae51a2e246c7a14e6987d22e6c7134eef970a2cba7a1cfbd1a2a3d0c6724fed969a26bc7094f439dba2cbc60c8c77182a070465e4ffb9416389a7fbcff71d663fec625500d96ce384a68dcaa915462f446df8bb31dba3ef468a8c0b0e720c346108cbd101e)))) (q (q (q (ReplayFast.packedGroup 6 0x2b845728d1712363ff45b38edc9fc73a248178fe3184a3fe46bf8d4d1bcd3bbe744902f1f7a34546729025137a114c8088f3918f637dc67a891b0aaa075c6f48d7f193a2b845728eef18323f9460a4e89a05e409455e8cfb195a32a47f18cc51ff230746f38c7b19ea15540eb901115723ff46f48b4307122d547448d52a02340548088b1ea05f3ef468a90251372403c5258c3d205e346c81481d70aaa3f4458b901d204a26f48178d1b201e40a46b38c9d03ae15547e890131f2a26e461e8a4b162e2fcc5fd80ff1a26399c79c8cf518f540767e081770156192c8068cc51979406e5fe84e91c262d545a24e67954a2a9c5518a4114fa29e47335013a04a26e48078a4b187a092458b4fd1949a378467a8fd0a05318341c48fbd1a2a33944db89b9137a2fec80a8a4b187a37a46bf8c9d14de2aac5568ae115ca3acc68b8de1162e092465a8fc102ee02ac8064cb5934e2fcc55481b9201a384c6058b551bba32d46424d1ba05e40944dc89bd201e2fcc5fd8a4d154a292c55e8aa7187a32a46128cc51afe1ab40988de903ae155467a8c7b1d7a3ce46f08a2714fa29e458b89a704923e5459287711866376c68988931b9d2c965928aa5154636c46d689291806346a817d025201e293455e8cfb195a32a45a18cc5071232348178ab910e205dc055900d1f9a378475e8c7b19ea15548148a4d204a2af467d8ca9198a403c8178ab902ee02ac8068fcd1bc23af464b8be717e62fec59d8dcd1a56040a814ccb303ad403648d89a7201a3b72817ccfb204a29348178cfb195a2d0c1c48c8d157a32a46629025136e403c5f98bfb202a257c5548aa31bd235fc8148cad16860e246468abd195233140988c97204a26dc4dc900f17e62fec80a8aa51496291c5518c3d10623ce47598df51bc232bc58b9013196636c46d689291806406a814ca271d6629dc53e902914f229f453b8de91afe33ec6568b430712403c5f98bfb202a257c5528aa7203a33ec6568b430712403c5fd8fc6a03b3f3471f83571d622cfc0408ca11bb6072c67b5029996634ac40c8081167e3ac48148fcd1c7e1ea480e8d52a05f075c2aa8cf518f63af479c8831144d40a667d8cad16860e248078bfb1f8d289e55e8ca9198a246c63b89b9163e292c61e8de11c7a2c5c5a68b85134e384c76e8b2f144e357a80dd01b18fd404e55e830315f94096807901512be2c7c6ac902513f2404c8148cfb0c1a0e24646902f205a3c9a817d00f202a257c6ac9025163e29347bf8c7b13f2404c814902f202a257c6ac902513f2404c0c08cfd1e8540be7e0902f205233ec7de8d1513f23274804857d197940be6bf8de903ae155467a502d82363cca814cb1f149a3dfc63d8abd1ac232b467a8f9d0aaa2bf40c081d71bd235fc64e857d1571404e80a895f1ab2409458f8a4d1efe31ec8078fbd1a2a33946fb891b202633ec3068389191a40a479981e108a63adc7e08b8502ee3b72814d029202633ec58f8a4d1efe31ec64e8d7f1bd2075c2aa8cf49e872c7c5268f7f19ea31ea814d0131f7a345480790092052405458f8ae515c229347bf8c7b1f7a34546728df71236257c6ac90250b323adc5c28f42a0533f042be8cbca02740544af8d59204a2c7c5268f7f18f6403c5f98bfb154a292c5238aa31ac232b467a8fe3168615547fc838903ae3adc6468de90b32045c0f08d7f1bea32746578ab91b6221c46595025963e293480790251f9a3dfc63d9013205233ec5fd8de91afe401c67e902b10fa3f02815cde91afe18341c48c8d17e61da444e83651e6632745558aad1bba150469582491f2940a658f8a4d1efe31ec6b08cad19ea3e742aa81d71bd235fc64e902110fa2ae2810cb43071232345f98bfb1496291c3b4889d1bea34ac1248cb2a04f2af40b38afca04b27e480a895f1ab22c7c5268f7f204a3ef468a8ce5163e29347bf8c7b1bee312c7e6902720422fec8078fc31f99409e80a90171d6540960eb855519ea31ea811c1c11fe53f0e53c8a7d1bd233ec3068389191a2fcc5528aa715462904124887d01fe32cc7e18fc0a0433ef468a8ce5163e29347bf8c7b1bee312c7e68feb195a358458f8a4d1efe31ec67a855503ae37a46bf8c9d16860e248078bfb1f8f29e453e8de9191a2fcc5528aa715462904124887d01fe32cc55c8fc399ee399e4188ddb02ca091c7338cc71f8636c27f5cfcd202a405c7594d1b993e406e5c18ed8a02f246c35689a91b9e278480b8ed31f263f3e5b38e06a01f403c7e7901b203e325c80d89b7202a29346f08ebd1d6631ec5378cf5168615541c481d7191a37a46bf8d1b157a27e480a901b136e37847598a6f137a37a46bf8c9d19f632a45a1838914fa29dc4af8bfb1fd637a46bf89f9202a406c4db8de11d6629bc5a183891f7a34546728a4d1d7a31ec6fb8a7d14ee257c5fd8aa9154620c471f873506ae354c7588b3f0bb230b480e4feb9572235c27a83090baa38fc6a98eb1190e3fac5934d1b9966346c80789f9202a406c4db8de11d6629bc7de8d1519ca293475e8c7b1bee081c5a18a7d14ee257c7e78bfb106238fc5a68b851bb222fc7588b3f1f8e020268dd00f13f2405480d89b71bc23acc53789bd193a33ec5a18a7d14ee293475e895f1f9e2f9c5fd8ab91676373471f8811129e32fc68d501f9f7a34544fc8ce5163e293455e8fcd134e) (ReplayFast.packedGroup 6 0x37346bf8de903ae155467a89af157a20c47e08ca9198a04c45928e5d163537366e68e3d1cce2d345c283831b322d1437086f91c8539765aa86f91c252c9e7f589b7191240547de8d15163e308c5268eb31976378463d8fcd13f233947f18df7164e3fac4db8a4d163e308c65d8c7b1f7a34544fc8ce51bee081c80a8eb31bc23f346449025203e39741248c7b13f23f8c43e8fc11f7a34546728df70ae632d40eb855519e939767ff8b4d1f092c9e8038b2710fa3f0444e8fff03723fb2593c9b7149a2c7c6118cbb18f63ef468a89f919ca37dc3568fe6996b26f430683891bd235fc64e8aab155a32d27f5cc89204a3ef468a8b1f149a3fac7e68b2714de3dfc63d89f919ca3f8c6fb88b91cba2c7c5268b271efe31ec7de8d1513f233946fb8c891fc63fac7e6860d07123234812901512be403c43e82491f8220c475b8b8519ea15540eb8de919663f0c1c18d371aa5403e58f8a4d1efe31ec7de8d1513f233946fb86ad135235d272ece5d1f8221f48078c9d1afe37a40eb855519e9409e22b8d04964f32247f58fcd1352409480a8fbd1a2a2c7c5268b2710fa409c7f58fcd202a3ef468a8b1f1f6227e46728df71896405c7594fb1963e293463d8f7ea04f401c7bf8c4b18f63acc4fc89bf138233947f18df71f82081c44e8fff1ada06340fb8b4f12da381a807c9f513e63652593cfeb1f9a26a47f58fcd1f7a34545938c7b13f233946fb86ad1ae92c9e58f8a4d1efd3f1e7128f091c39401e6a58cfd1a6a075c6f490071afd3f8e6128fe319e93fae80a895f1ab129065c48d98991332245208feb19f62af47e38fcd02ce2bf27e3c9b7157a33ec6548cc5202a257c6f08fd11d6633f43b48525157238fc7fccb4d1ff932265208c89148226dc7f58cfb157a32a4662901512be3f346f08fd11d6633f43b48525157238fc5a68ffc991333ec55e8ca9198a1ab47f34d099d9a309c7da4a41a02a257c5208ab91ab23f3443e8cfb157a32a466289a90d5a35d27eccfd91a11289e5a78b3b935a3ee2806c18d1ad929067f58abd19f632a466282070d5a409480a895f163e292c5208e5d1e72312c6ac8c7b1d663f347ce89bf138222747ff8d6d13b606346ef89a51b9d2bbe0c681f69a6f081c5a88d369cbb2c7c52687691efe3e7463d4feb99f632b45a18389157a32a466288b9204a29345528aa717ce3fac53e8a791cba2ae47e98aef11fa360c6c8900d17e612e47e68de11fa23af42aa81d71bd233dc6ed81651cd62cec6e64aef9cba2ae480a895f1ab23f3443e8cfb157a32a466286ad15dd2cee6f48cfb195a2d0c1c48c8d13f2325c55e8ca9198a3ff41e28b551966354c41a8b3a9cbb3fac67d8abd1952331448d89f918ee409480a895f149a20c472e8a271d7a31ec67a855503ae322471f901f1f9a3fe46438cfb195a2d0c1c48c8d1f8d39767f58cfb195a2d0c1c48c8d157a32a4662891b0d5a27e463b901512be2c7c5268f7f1ab231ec7e68cf50aaa3fe40eb8c871f8e2bba644ccfb157a32a46628207169a3e127e3cfc7049232227f5ccfb195a2d0c1c48abd1952331448d89f918ee405458f8c23149a292c5238feb136e3acc65d8e5d1bc2289c63d836b1f9a33d44d385551ff2075c6438de9164e354c5aa86f91c253bbe60c860316313fae67d8abd1952331480a895f163e312c6ac8fea9ff32e1c5978edd1832007458c4f979f2e2bf2812cd4b204a26f47fc8eef201e31844fc90271dde3fe455450279f7a34546728f3918f637dc813900f1dde3fe481289bd202a2c7c6f48d7f200e32746128cfd15563f0412f8fb11fca3ffa813c1d70aaa33d2630ca6f02363182807ceef1ff2403c55e8cfb15522ae42be8afc955306042298f9d18f63ce2777c9f9204a26f48078eef1552409c63d8e8918f626dc4dc9015149630f47598de1162e2a8c0eb855519e9409e5548eef1ff240944de900f17e62fec6a58b1f149a3af479c8de114de29dc53e8c9d1afe37a40eb8d350a4a38f48138fc110e2253c7ca8d7b1a56020459f4e8994de327467a8fe39afe3f8c2aa4aa39bd235fc612887d1f81409e4dc8c3d1496409c58b4aa99dde3ef468a8ce51ff240944db89b9137a403c5f98bfb202a352c58f8a4b15522a8c61e8e891e723acc63d8de11bee2c5c4d390211bd240ac6bf8cfd200d40860eb8d671a6a327444e8fff169a384c5fe82491f2a34ac40c8c810df22d12744ca6f0ed2318664e8c611a693f8e6f481d69ddf3fe481289b71372403c5f98bfb202a257c5258abd15522a8c61e8cfb195a32a45a18cc5071232347778cfb195a3fe481289b7201e40547f18c7b19ea3e742aa876903ae3acc8108e889fc733ec6568b4307123fe481289b9201e2fec6a58a4d149630f475e8f391bc21da458b8d351f8e075a777cab910e202ac7778c7b19ea3e742aa81d71bd232cc6bf8fe314ee29f42928d2b1032020459f8eb10ca222144a78c871aa638fc5e88b171b7e269c5ac8e129fc740545258c3d1d66378443e8b169ddf403c81289b9149a292c61e8ebd1bc221f458b4e899bc23f327fcc9f91ff2075c2aa9025137a3a246b38c9d201e3bbc7f18fc1205e2fcc2848d131a9a33d463d4d4d97f62a945538f391bce29dc53e8a79129e376c6bd8247197e2cfa7fcd025137a3a248078eef1fc63f040bb8fbd1a2a33946f48d7f193a)) (q (ReplayFast.packedGroup 6 0x2a1451f8cdb1d162e8478a5039978240e2780cf011c8d34de4a58d369b6330ac6d84c17998a12941bd8ca9182e37bc56f8ae31432333a68fc4a51a3d40e681c8f149f1f2a245428f8ea0773b2481cc2c31d8540de6708b15014a3bc281acb4516930e0c5a4503393fe3b62818cb7f099637627dbc7f709962e147db8ed29e872f646ec5013936e40846538c4d18e23ad4611501d982a00746984efd959631aa810c9b719c640825afcb5f1df940a60858243131d3d3e7a7900e9a3731448074d4d98463d3c75d502f952a36fe42d857f162140ae42d8b10a04331446924b3f96ae34ae1988e069af72b5c5698e329547250c6ef4c3d941e0152744c16d19d933066a38cc0a02f04c47038ed917d2300c6d94fb188263bd269bc2b7131d3f0e75b8c4d1f19403e58e8de31d76312c6264cb59da61a2476a4e6795322ddc5c18c3f193d3da67b48c529637338c5a34b2598262c8c6718d6b14862c9461189b9194e2c5c6388b0f147e3aea592cce31ad6290c6258de31a2631c2521cf69148537366288f169a27338c6534f239e46257c4de8eb6a03f2f746af4f5d801a3d727f3c757154f282477c4aa5985a32025d6cbad16293f363c68ec49fa328247af4b05960a28bc3fc4a478bea355a525cb8907a23b6258ccb891dad3bbe04f8ed895df2d4c2678fd99696386279ac4a906b634424eec5d5110e366a520c3b5091e345a554c65318392d0e5b28b631c392c7e7838e76961b35dc0464ab9884a360a61cca0b1c59358e7398e16957b16744d78b6916ce2ace5598e1698c339dc5b290109bcf2e147694f978df22d547214c2998523b2280dcaab193a406a661c4a503821eac6614fa794163e9a808c4a51dba2cbc0e08cc2a02b31dc18684f71e513f065c18b2ea00331dc2eb856d2001401e2968daca04b2f346524c898c06389a7f1c6031416254c7f14cfb99f631da7f1cb931c4d37de5c98df699f70a6c11890009cbb26bc72e4df78ca6389a7decc77076a123c8004d4b935209246ba4d5f9abe352c63d8fbd1a2a27e46728df719f63f8c6449025200e06047e09015169a3ff2812cfbd1a2a357c6a58c7b13f233946fb8207204a40445a68f84a02333ec6a58c7b1fc632248088f971f813ce605a8a051c4d3e5e6af8cfb1a9631ec7de8d1513f233947cb8df712363ff45b38edc9a9733ec6af89bd191240947de8d151a963ce46f3845318c22e1455e8d91969a3ff46c88cc50e7232f255ecabd1f82358c57e4bff88da2be267dcabd19f632a466289f9195a357c6448bff169a3f947fe8c1d18722ae25ffcbff18f62af467d8ca9198a246c57e8d5f1912404480a8ab91f3a3ff45b38b0c97ff2af467d8ca9198a357c6448f391bce114c5a68ffd157136465c28b4d136e23f44d78e171aee390c7398d9111be12626c8c08d06e21b8476f8d831b22365c51c850917fe25c47704bff97fe27d410d4f97937a33d42aa81d71bd235fc64e8ae11f2d405680a8b1f0236097c7ff4d5f963e29347bf8c7b1abe37a47de8d15163e29347bf8c7b13f22d0c3068389191a3224554900702363ccc6bf8c9d201232f45728ae1204a33946fb8207202a312c759895f04be3adc5208c9718fe2f0454f8fe313ba3f0445c857d1e6a3e54312846d1fb2201c78e8aee9abf075c2aa8cf49e8f278c2be8aee93c712a41ad8ff295df366c6c185c30c063fca520c9c1137e29046b68b4f15dd3cd64e089bf040e403451381f695532d0c58f8a4d1efe31ec4fc8fe313ba3f047de8d1519ca37dc48d8c4b1912409480a895f1552078475b8b851e6a3b72554cfbd1a2a27e46728df71172246c3068389191a40547998eb315523ef468a8ce515c22b948048ff513c52aa664e8d7f1bd2075c2aa8cf49e6b3ef468a830d0e7213dc79a49e3997a31044f1857d1b353e5e5728ff493bb2d0c6448453204a2c7c5268f7f18f63ef468a89f919ca37dc10390110302401c80a8c4b1d66246c69c89dd1ad92d0e80a895f163e2d0c7cb8eb719f62af4554857d15f92aa655e8cfb1952331448d89f919122ae45548b851e8e3b727e9cb851db93e5e5a18abd19f632a466288b9123627e463b8c89204a40544af8b1f149a3e5c08d84531efe3adc55c8c7b1f3a2e147e98d9b1b063b7c3018a391abd3e5e5a18abd19f632a466288b9040e27e463b8c89204a40544af8b1f1f2e06046258eb715723acc7778b191b2a277c6b64f9796862af467d8ca9198a246c4fc8c77202a257c58f8a4d1efe3adc63d8f9d170a3e5a58cccfb13f22af46548c770c062c6460c84a915f92d0e55e8cfb1952331445c8cad16860e244fc8c771912409480a8b1f1496291c5ed859904be045c0f08de71572312c6fa8c7b1d66351467a8f9d0aaa3f4c0eb8de914c22a647778bf30a122be40498cf69ddf366c6c185c31ddd2c9e6938d9e9fd7402465e4c8999122af47f589bd164e29bc64e8d7f1bd2075c2aa8fd11f9a2a943b48aa710fa059c57e8fc0954f3fac4de8c89164e29bc64e8d7f1bd2075c2aa8fd11f9a2c7c5268cf518f63af455285251c7a2d343b489af157a2a9c6628ca91f8223f4721893f1fcd2a9e3568fe6954b29345938feb137a32245378c9d1afe37a40eb855519ea31ec75e8fd11f9a29e453e89af204a2c7c5528aa7200e407c5f9887d01fe09246898f951bb605941238e6b198e) (ReplayFast.packedGroup 6 0x40c4659855b17f232fc57c4ccfa11e35fc6f49020a0632d4c4f889ad16b626142678aef1d4a234477b8e20997f32fc008508f930a423c6f48d7f0c1a0e246468c910aaa412484c8e47160637ac4d68b5b20fe2f7453090310d76097c83485991a6a403c58e8c9d20a62e3c6388ae115ce27e468b8cf518f63abc65d8a990e86351c8198ccf067630dc0088af91a0211b43238a072112276c76d8b7717062dec5c38be50852327c62c8ceb0afe18848235031a11e37a46bf860d071232346488555209242645ee8e47160637ac83f8f33193a2b845738b2913f22c7468b8c7119ea31ec7578cbb1ede351c5a790311afe2c0c4fc8ae71bd63abc6a390991652155467a874315322b8468b8a6117ba391c4c3860d0712156c2368af90cfa25e40088d451cae30d46168c37198e040c6b28181169234d46a9800d1d4e327c2bf8c5d02e23cda6b2cae71afe2c0c6f589f91d5e2ca45588aab0c1a0e248298dd71dfa327c5c48d651aa60a244f78766a0633e542678e490b0a40c462c907520a6060469a8ea72085333e73389db93b63f6c6675075969e133c4d68e0911ae0f1483a8f351a013cde0118f369d4f2e3c5a789ad16b626147538e091c16333c7828a0b1ced426e5c28b4f130e2d2c6ec8bd91a6e27ec79b50998c1a0e246468f33193a29c45398b279ed22c3a690caf91bfb00446188c3718ba05c46fe4e49969e26b47244b4b969e26b42c28345169541d65a78b4b0b0a0a8c6b689df1b35330650e8a1b142e37ac55b8adf198127be4d689ef1a020d1421f8d56a1272b5c56a807ca1232b5c56a83b0a12f2e1476b4d65969e359484386e0a11f338c7a749db971e26b45ad898513b53f6e5c789ad16b6261459785c3061a39cc84485e109e23f6a4edca0b09ee422476e4fb79f163152753cb85171e2d3c7e084291f6e3a9a819c30d09ee333a780ca070afa03a2506c74315f1322e55b8c8a9d4f2d3c5ad898705b611a47538a0d20663c0283fd07f13b641fc4dd860d071232346488555211e37a46bf904914862f747ec508fa04241fa4edd0211bd241346bf4fd996a626bc7ec8d75127e39043988e429fb32d4c4d781b912da3f6283fd07f1bd235fc826860d07123234799907f1bd235fc3068389191a32442aa8c9d15c227e458e8d1719ea31ec65d89db1bd235fc64e8ae7160637ac4fc8eaf0c1a0e246468c910aaa41245708d17130a290c84790971afe18341c48c8d1922155467a8b2918f629cc8248a711ed22c3c57389ad130e391c0a390911afe26b484989d4a12334d4831909120ea327c6908cf6a12f3e5462b8d0093b737a46bf8c9d163a155467a8c7b19762b9c5818deb1d5e29cc8248a711ed22c3c5948c71130a290c4d68b5b1c8e3dbc27689db193e425c5a789ad127e0d1472050979a7234d484b8a95169e26b45e08efd186e2c9c62d90310b0a0d145a550979f2a315c6805095935a2d6c4c2863f0d4224fc78283451c822dac5048e769c972ed46de4ee3935a260c6e78d7501fe25b47718e4b1c11424e43e889d20a534666f48d53191a34646594d3989da2e3c4ea8dcf09e227848448d38a1232e3c4d68b5b130a2e0c84790911b9e13c44f090891da542464d689d5211f26b45ad89850d4224fc1a28e4116d63c1c5048e769bfb008c6fe508d99b634bc52980231d21348654a857f2056317c1f7833b0d0a127481480251a41422e54a8ec8948f133c4d68a09148d2c7e58f8e0aa11304a416d8f0513d9421e4d6800d16ae3902842c68520b63812841c4191da542066718d4ca0ff338c8078ca718e141f64d68b5b130a0a547c986a11e0e39da724c4cf169538163428c371af638124edcb89169e26b427689db09da2e245a789830c7e1a8402a8e491ce23a6483e8ed693b7373c7c989db169616146ec507da0623b3a83dcce31a9941e614a8e40a0ef1ab44d78e130f9235d283ac0ff0886311a50acc171ac232b464e8d7f1bd2304c5918ce3194e31c475d8c231ed231d48078b53135a381c3988bdd1c25347e6e789e11da5305e60b8a151a3d2fd64bc8c2d0cfa395c6e18bf51b7941ce5a789ad0b96381c3988e12a0e331e419d506f8cce32a2836cbc114a53f763d0906b1aea3f744d38f76a0d71cb435f8f76a0d3078479950679cfa0232832c22505263e42831c41907523e42650cca11bb540de5b58e409ca3316462d8e511a3a40da830c0e700e63dda82fceb3119a312a82eca83150e2f2c82dcadb1c653eb639a8fac9e37292478d5059971a415a5d0ca8519b640e45d050579b3222fc6ec50559712280476c505395ca2b8468b8b0318aa2b9c65589f919c941465fd8d7f07120c2427a8eb11aa624945d28db8a09f14947cf504d8c1a0e24646904b193a29c45398c751ed2412464885549ed33da44c68c52a097348c63d8cf519221552824cc23208a26f44db8cf5193a31ec5378cbaa08f34746e482ab1caa34744c78dc9159a3bb2660cccf1981411667a8c7b1e25410e64f8bbd142141067cf8a6d14d63da45874efd8afe40e2690c47f1a42335479b4e479b9a32746288b28942308843a18a61153230fc61b801110222be416f8dd6964f20444b98b26941b28345088e469be71c343238efd1be540fe5e58e8f95b63a3a81ed03d0dc130a6530846d0c4a30a457c503d919a22244fc8a1e9bdf2dfc1958dd89743))) (q (q (ReplayFast.packedGroup 6 0x11b457c867d19d2114c53b8c551a6e3ab2669d049044215fc6908cd31f9239242528e0f119a3edc577859d182a114c6454ddf83c2414a6f2cc751ed2338c4a18d6b1bca26e45a38dde99832f742298f8511ae31527e1cd7f1bd23b8c6349031201e344c6384ee39afe37a483d904d130a3b8c6bf8de919c641347e18cc10b963f62660c52520a53f0e6bf8de9201e344c6384ee38236290a818c3a91fb141266538b40a0a7414c71d504d9afe37a48108ce31e9d351e43e8167197a394a592cb251a8e37a48268d7e9a8f351c5358a6d164a31d47b48ce31a992c966a3860d071232346488555164a37a46bf9049130a40c45218a6f193a33d463d89bd1606325c694895f1dc6351c3068389191a32442aa8b251bd235fc82489852062290c5378c9d19ea31ec4de8c971a52257c7e18d470c1a0e246468c910aaa2c946f48d7f209226148188a431c8e29b45358f69161e0efc54c855b14c211b457c867d18f225e45ee8a7b0236424c84d8d349f8707847e14ee399663b8c2678a1d1bd626b45a78fc91cfe3c44660868d1d5e34cc6804ee383c23f0a818cd4714de2c946f48d7f193a285464b8d2912be18341c48c8d192215548248cf514da29ac7b48b0f18f6391c8188ee31a6941e64d68b5b130a41e26b1cb8f135a2d6c4c28b4f1ac641e631f86a1127e3c1483c8e769dc7286c60c89bd1bd226b44e58389191a42546b18fc31dc62d5c6a98e57211e11e41df8d7f160620c40a38a171916315460a8b090b8e31147568d3706d5423e6598bdd211d395e43e84831ae93b8e84a89cb17ba3b8a6b1cb4f0abe3b8a818c60d07123234648855514de37a46bf8c9d19ea31ec4de8eb10a4a3f0a758cb4f139642545ee8ee2964b2c946a38ce31d62329c6388e471afe40c45928d4720f6338c54c8a611d62329c6388ebb14da29ac7b48b0f085637347238a150ab611b457c867d002206c463c8c37023631a46b1842b1532156c530846d15f200446638979185a19f44e581e11cae2d4c67489ad1c763e646ed8e97206a2d247528b450df2386a74bcb831d2e2d2c7a18d369d2f3ab462a4d63968215fc62e909102e2008c560503199a6046c63481e11f3240c26edcb8316a626b44c188fd1bb6358c74b8e99141e376482b9097119226ca6b1cd631da53ede4d6822511fa2bba645cc8b1f6d376e03988fd1c35394e6458cab18a93ac6671900f194e31c281ac4cf001a40d47ca5073972a3bea592cb1b164a41cc5ee8fd89f6f27e47db507399c6403c6538c70a0a7314475d5099969e381a840cfd9201e344c6384d479a8e41346bf8de91646304c63a90811ed1423e4d6908e9943282470e4d478c1a0e246468c910aaa351c82489851942290c84c90531c8e338c8398eb1165233d43a18a99155e2aac53086bb1bd2097c69a8e530c1a0e246468c911a8e391c8398555209226146508a4304be34d45ee909920a6338c7588b2919ea1d0c54c8c7115622abc5568aab14c21aec48d8bed08da2be433e8979002230cc6168c371bb634647338e5d13b63cbc7694e539966291c64f8bc50afe30fc342833b186e332c6168c791a3a394c72a8e5900222be432383ab1dda133c5ee8b2918e2412484c8b03135a2d6c5ab8e5d13b640b43a18a9917ca072446a8c590c4237ca816cb8f0b322f745948743153231c413f891b1da62da45bd8c590c4237cc1d889e71c3a281c468902d1fd53bb66a98ba51902370c0128155175e263c6f98eed11aa2b345f18ecaa05b13d46824f2f9cb231e45f281c918b218841828d3718d62352758c60d071232348348c9c994341cc6a38e4719c618341c48c8d192232848294ddb8216090c24e8dda9fd72b9c62a89f91fd632aa650cbdd1bd215548249099135a1ab43068389191a32846468f32994332745558aad155e2ac47ae8fd91b9e35d44ed8bd308862fcc1248cf7196634640858ca1103141ce829860d071232346488d471c8e338c8398a610aaa412484c8eb1153a08847998c9d15ce33d463d8f6f0e8615fc5138cb31a4311b46904eb197ba155482490991c8e081c3068389191a3ac45ee8a610aaa26b478b8f2f205a33d45138d35193e32cc54c87430ab611b457c8c2b202d3ac664e8aab155a2abc5948cf518f6327c7b78b89169e289c7ae8dd920ae36646598bd91d622fec5fc8fe9190941ce2aa9049130a290c4d686ad19ea31ec7b78b4f20e6381c7c989da99d7255c4478e3693b72c7463e8cba957310e4828cc831b7140ce2968ccf97a236ea6a3cd7f1bd240846718f4ea11f09246ba5017970a2d3c1038f8517f6405a829d0530c1a0e246468c910aaa423c6a389f9199d351e8108de91afe412484c5053a09a35fc6f48b231826420483fcf6918e9333e667907f0b32097c5ee86bb211e26dc6928c71137a33a46f58b530c1a0e246468c910aaa26b48108cf5194e37a469a8d7f15321d0c64e8ae115ce414c75788fd1a8e390c8198469197e327c5e2857f187e30a466d8f950f360f148288ab8997f2e0c76e4ab99c862ae2667d08f137a18341c48c8d1922155483f8ccf193a40847238cf5155a2abc5708c7b1a2e3dbc65f89bd193a2b9c6748deb1d5e2d4c4f889ad16b6261403988fd1c323c3c6808a0713d932fe82982df0e862a645ee81811a6a2e145308b53071232345a590571bb236647588bd917f6) (ReplayFast.packedGroup 6 0x417a69cc20711ae40347598ff918953cfe79f891b164a34e45378c9d1afe37a46718f6113ca31346b18b891ad6420408d8c69171e27e45048ca718e2403c7cc89af1fca2cbc7e34f3f964a34e45378c9d1afe37a46718f61189a358c5c48ce92102305c6538c71201e26bc5a68f3f164a313469c8a6f193a35fc6f48ce31ac6329c638900f169a26bc4f88ce91e9627e46728f6113ca2e246aa8d6b21022fb408d8c691f3240f46ec90571b3241544d78841025e39c45078fe11f2e0dfc3bb90451ba9415658c89990d4641545048b1e9e7f3e5408d8c691f3240f46cc88d708a63d326b0cc4d1ac2308a6a8d031193e3d845948d5119c53c6e2fa8ed8a027338c8094d39a06231ec3a28b2519d234e46f48d7f193a27e459490091fde327c6268fff171204c478d4d3999c6404a78dcf4b1db210fc65e4d619d6a26dc8075081964a31343069081139a35847a48f450d5a3c6c4d48d391e7e14947938e5710623d3279fcd391672155467a8c7b1e3626a44e68f491e8a246c30b82070d5a286c50b89c71386313479f907902be2a5c59c855519ea31ec79f8f1b135227347a48f4502621ab47a58a3f1b0e3cec6f48d7f18363c5c5d08b891db210fc65e4ba1993e2f045d08bdd001235d46938fc8a1032c945228a3f161e2924840907d14de272c64e8d7f1bd2338c58d8d6b15ee35543518deb188637ac292907c988731a462189a91ad633a47a586ad0c7e1a846628f0513f2393c67283a918c232f2621cca71352395c5ed8ce9189a2afc5428c71201e3dec6218dcf17e609240b389951f2a41c40988e5d1f062d147b08289178a2a54494903b15fa2fdc80d8f4c9a730e246468f32a0f33c9c5c78b8520f2157c72b8ed31dba30346ba8dcf1a72059c4ca89931e0a3c3c6ec8d6d046605845b08b311dc21d246d34fc990fa3d52838cf4b198a32f2630ce73171e281c6304a1f97063f0476b8ee11da541165c38b2f1dba00746884ed796fa3b5a6f5d081164a41f45378c9d1afe37a46718d6b1aaa1a8c5228a3f161e292458d8af71352272c6268d631bd62c94626907d14de32746bf8de919c6358c8408d6b1aaa1a8c5228a3f161e292458d8af719d2411450f8b2514de32746bf8de919c641c42e5900f1a2631c2838c13113522a145438dcf1a962f4c4ca8f9516323d8454d903902be41c250fcc4d1ac633146538c71201e172c4d48f4b1aea059c65e4deb98d2157c6f58d6b0c7e1a8449f89f9143e393a6f5cdcf132637ac8078d1318e137ae5c28b4d207a3762838d071045d35564dc8d1a9ef331c48075045989a358c4d486ad1aba305c6538c71201e172c5a68e1911fa1da47a6507da06231ec3a28b2519d23d2c5228a3f161e313459c8a491fde3dac3568af7135241f48228ce31bd235fc64e89f920123de46bf89a9184a35545ee8d749ef334d47bc8d7502ce32f2822ce471afe37a48094d5599d221f444e8f4ca0fb2c94840903118f61d144ed8a45147e2c3c5248f6b15ee3fbc6268fff13521ab483e8eb31aaa312a4edcc4d13b63acc62589b913761a8a4edc9bf13821a8a6aac5cb169a384c0dc8d74a0632c9459c855519e93fbe5928ce91e9627e46728fef193a35fc6f48ce32027404c68d4ed78f763b5a69cc2070d5a26a46e78d75132613c470e8b4316de376283ec4ed03b2373a7e7cbd11bf542065928ce91e962ce42aa8a45147e2c3c6268a4921023f3c6f48d7f1c8e32744fc8a6f15c22b946728d1719ea31ec3a28f6b1ffe2bdc83e8de91afe2ce42aa8c9d19ea31ec3a28ce91e9630944fc8ce515c22b9468b8a6f135a313469c887d113a3d3269ccd391e9627e46728ae115ca345c35689d49a733acc6258b531c0e1cc4709906b1a7141f669a9077189641f47594fcfa1022c945228a3f161e31345248ce31f9e2c6c57b8d630a4a31a4818900f194e31c283bc9ad16a60ea483b4d39913a3d326b1ce3d18a2378a7e7cce32026346a83ec91b0d5a2e3c4d6907d1f9e347e20c8d1ea12b2e3c4d68b5b130a2e0c84a89d51b9e13c44f090891da541de83b8e06a1032f745a789ad164a33a47a58b390aaa291451f8b0f149242046f48d7f193a27e45378ae115ca339467a8d1718f61ab4703874512da3dac6ba8af6a1032f745928a45147e2c3c5248b1b21022bda83ccb8f169e26b45ad898520f234e46b14b258c1a0e246468b2515ca355464e904b1922391c4ed89bd0aaa41144e38deb1486046c69a8cf518f6078479f8bdd15322984820842b19c62c0c5718fc91966156c2368af90cfa426c4bc4fc9969e26b47e48e491bda16146604deb964a276c5728d55193a18341c48c8d209632442aa8cf518f626b45718b031bd63abc4e18e47142a2f7450e8b2515ca355464e860d07123234648855519ea31ec8278eb11e7d287669a8d631e7e20c450e4eb1964a2b946aa8c9d0c1a0e24646904b1d62276a50ecc1b143a27cc4fa8d471aea1ab473c8f411e2202347298d010e722cca4edcd550c1a0e246468b2515ca32746488555138626f44ed4d55964a35546bf8de91646304c6f28d7f1bd241ec67189851f86290c8268ddf164a35fc6f4907b19c626147e18a43153229847718c69209a2c8c6098f69161e0efc6e68ce9135a261c4e58add15c628546698bdb1b9a272c6538c71201e3e645238ddb1f2a2a642ad83bf14c2)) (q (ReplayFast.packedGroup 6 0x29bc6e68fdf1a6a3e746368c7b14963dba7efcf2712362b945708b832045373664b8f27123632b45268b2915ca2b845378c9f18fe3e747b78b8520453d267a48cad164a343c75680cd1b9a156c15b82891fbd3d262368c971e422c9465685651d56343c7938207149a2b9c5728ae1155e2aac5398a7114de3d24655855b164a32b46878ae715ca2b847608be915321d0c4fc8f8b1d5a402415b894b1e4636bc1f782d3017a398c6188e6b185a3a4c57c8a8d1e8a2abc5558a6f17a240cc5d98ba51b4237046eb870720d13d168018f6519793d267178b0f173e37c434284d51ed220646408be911822b0454c8f8b1e46273463d8cf51e9215548018c9117a240cc6468bb316b22e947d08dc11ffe31fc21790611712415c64d4f49995627e48048f271eca32f24e6cc23195a293453790049e4f32ac5728ae11a2e27e46725069959215a27b2ca03172a3d92791ccab13f240245728ae11806162c8018cbd172a280c77c4ec1964a343c6568fdf056e3ab26e6ccad149a2abc5558a7314e22e7c40c828919013f7e5578aab1fbe3202674cb390aaa31345bd8b8518b238f46388de299931a0c6d04fa3952e3e8a741ce8319ba33246404a439ab6290a68acc231c8e31c475d4b0399ae32a42b25021a042338c7a74cab86f632ac55b8b031a2a2c947568d0e99572c0c68a8b251956343a6bfca6f1e423daa694c95f1e431d1463d8f21192e34a2581cb031afe37a46748f3b9e7637324c6c98b130e250c4c68ec099e3293455f8ca8949b29346788b24993b2c8c609907e9f1727e47c54f1f93763c7c7894e47994e324469a4db59b6a214c6d750819d56159457f843f156e2bf2592c60d07122c948408e47191a313464e90691e4532766268c9d02363c9c4e68f491e8a22e451f8d871e7637a46bf8c8d1e322ce42aa8cf51e2e27345418abf150a2a1c54c85e51e96327c3128a931f8d3c666598f1908a63d5278cc3c511ae3c62549ca930cfa31e45d88e60993b32347994f4b970a27347a48f4502623d2c60d8ed9087e32f2809c9af16a63ee25d8c057045d2a4e56d8bcb14c22a4c7e34e479c8e2ec40f090809c8f2c9459c8e47202634d46718de91afe32747f788b9026233a47a58c2513f233945728ae1155e2aac5d8903118f61d148408c4d150a18341c48f9521022c9459c8e47202634d46718de91afe32747f78ce91e9630944fc8ce515ca2b845578aab176240c463d8745189a2a14306838917da354448d8ae515c23a226a8cd51153a2f1469f8c290d0a2f742cc8c2d1e9a346422b8ff70a12024c67b4f959f2a3c6c6a88d3f0d0a30b42cc8f4d078a3fd47bb900b1fee312c22b86031d66354c60a8ba51832170c6cd89dd17f6333c8014f1b97063c6a744cf4b13f233945ee8599197e3fd47a650139762097c8404e479c8e35fc6f490129eef0a4c1128f769cd3282c734501d894a40746988add1d1130e65cd8c38961b2d344d783c511ae23f45868a2c97632ec47ca8b251ec229bc64e8d7f1bd2338c6aa8c4d1ac635ac8408f3f19d23d2c08d8c6920ba2ed45de8bc713f233945598a270d463ae47cc8d1318e13ae61038eb9076633cc7f28d1a976b41747b08a6f193a35fc6f48b2521023cfc6718c4d1ac62ec408d8c691f2a2a745da8c4d1ac629bc55f8a8520de305c7f6905f194e081c6018c711d86403c7cc868506762d347f28e391a3a3e1451189411eb20ecc7954bb5976a3e646898c70976b29bc64e8d7f1bd22c94840811b18d23e546748bb514de32746bf8de9164a33a47a588d71b22403c6898c70976b114c7a64ab39ac6129460a901d1a62329c5058b9318e2403c7cc89af169a1674559505d9ec229bc64e8d7f1bd22c948408f3f19c631346b18bb1023631a47ca8d551ad633a482e8bbd178e417c5da8207144e1a8c5ee84531e9a235c75ccd6d1f0a0cac5a68eb91ef12ed67a589f919ca12945da87571a61417e6aa8c4d1ac635ac60b8ca7040e289c63886a3201e2d3482f505d953a298482e86851aaa31346b18d6b150a3b0c6018fed176a081c0688a270d46114c7a6814b078a235c6b6899b1b112ed67a589f919ca31346b18b85198a329c6388f99197a281c36b901119860b6c75484ee9fdb31346b18b851aaa35ac60b8ca7040e03445138c710d46403c7cc8b4d1fda37640dc873113362cb25d8cf6114de327479f8ce9210218945928d7f1bd2338c6aa8c4d1ac635ac5378a9d15062afc5428a8714c2046c6348fc712f2004482e8e39186e40ec5d88bb3176a2ef45e38e331ade18a4022820717ea2d145a88f5d20be1a8a6b7cc4d1ac62e147a584a5198a27e46538ce518e2403c7cc8c15141616746b790111979417e6538c6718e23e646f74fc788da298453c8af89ec340c463d8745164a31347ff90811e7e40c463d8745164a33a430683891fde3d846718de91afe309464e8fc71236081c7a589f919ca40245578aab18f61d146268b3920be2fb46b08c7118f61d1454e8b390aaa2a245428a3f178240e4342833b17ba06046168f4d1ca22dfc6428d6d1b320cac5a789daa0bf34d482f8b8515ca2b848118cbc9f8f3e544fc900915ca2b846268b391f8e2f7451389db189a34e40c08f4c9f8f34d482f8b851e9627e4672891b204632f27b0cb251ac2329c6385023965e408c76e4c8597f603b4642505f8fee) (ReplayFast.packedGroup 6 0x2c1463d8f4517f627e46728bdd1e8d28466558b0518f63d145fd8cad164a27e46728565142232ac5728ae113f2339440f8ec1200528467558bdd1e8f15f45708ae513c63c9c45c8cad149a29bc6c18f4711fa3e42760ca73160a31ec4e6898d14e2314c5878f4514de116c1668bdd03023b045e38a10960b32ac6568cf50aaa32445828c31196e2c944fc9009197a3d145fd8ce51a1e3c9c13f856515ca2b845018b9d1d5a2ac463689771eca3be47919003087e116c7558c211ebe250a610cc97195a29345398a711c5e2c3c3428f6918422732558cb9d14061f3c78cc10d1df12c166558cad164a27e48048cbd19ea15546488ce51e4e1f5c2b28ae515c22fcc32382df08da30447558c6d13c604343fc8051151a30645cc8c14986332ac6568b2513f2402465e8cf50aaa3d14672856515ca2b846188cab13f2402465e8f4517f63394793833d0fae2b9457089e3160a32ac4fc9009197a2b845728ce513c63c6467a8555192232347a28bfb155e2aac296812110d62f446368c9b09422ac466e8dc3176632ac5388cad149a29cc7428943186e2b8457289f919ca278c57389fb14063a1c7df8a9d111e294a558cf270fae03445588aad048e064408687f915f630145f5821317e23042582d0030afa3f8c60a881f160a3062618ceab0d2e0e0c8018c6d1e4e06447b24f178ca63c5a78cccab195a2c944fc9009197a33d42aa8c91191a3d145fd8ce51e4e22e42b28ae515c22fa409d8c6d14063d9408690031df21a5c4358b991d56326c60a89e3094230640708bdd1b35328e22b8cb69ebf0d145ab8457173a3412668cc6d1a6936de5e28ec4a04f2d5c00690269a5f3c9c5728ae1110e3f8c7f94f4b944e32ca813cb971002409a7a2ccab195a2c944fc9009197a3d1467285651ace3d2c6978bf305be191c7558db719562b845728ce513c63c9c3eb8d671bd204343fc8a8d173a2e646688c1500a230626dbccb3196e36dc6084d2f99563d2c65689f9201232f45018f4519ca3c9c48d8a4d165231c46b38ae515c229cc5388a6f1a5e32ac4fc9009197a280c7a28f27196e3d7c6558f4b14c2328c4fc9009197a2ca45398a71087e0434636855519ea31ec64f89cd153a2f1c4c68c53161e3c641108c3700221d0c57c4f5f92ee3d7a697cc91196615540868cf518f627344c68c5318ea34b477c8b6917ba408c723825f149536de5708ae513c63c9c45c8e6908ae305460c872717ba2cca7a5ccab192e32b45928d0f1d5a27e48048cbd1406328c7a28f27149a29cc538858b1e9632ac6568b251a1e3ab42368ca30b1636dc2a089f9201232f45018f4519ca3c9c5948c71155a2aac4a1855b056e36bc1f78c5f1a5e30c46378bdd0b3237347ef843f1c8e32dc0d68f5e986332ac6518cad164a343c756858b0ab611b415b8daf07de317c6978771186630c44fc9009197a36dc2a08acf05921a0c5308f450aca2b945708eab19de11b46568b251a1e3ab45018f270fae2ca45588aad085e2b245f88c931172323465b8c11193617a444287ef17ba366a649cc910aaa33d464f843f0afa13ba677cd3d19de2a7c3a18af89e9738bc58786851ed2273463d8cf50aaa324465b8b9d12ee3be421f8c2198fe2a745e386251d8934be5e38d2e959f32ac65689f919ca15945728ae1155a2aac60589e3159d36de6568a4d14e629c46578b9f0ab60adc6d74ca399562b9457089f919ca400c8048cbd1e8a3c9c5398a71194632ac5728ae113f233948019009197a250c79383451ec9328e5878f69139a31ec67a8555192232dc4bb8f64959f37747554f17982a3d262c18c189e8b32ac4fc8ce520123c9c5728ae11e8a250c7a49003197a0d147b24f4999562f447a28943195a2c946878ead1e9227e48048aaf155a2aac65e8f1717662f1c5df8bc91b762b3c1b5842f079e328c6db4f179e2e30b45578bd1155636ec5ac8c8117d23d144a18f27135a381a78bccab195a2c944fc9009197a2f446878ead1e922b9457084d508b23c5c54f8a9d1b0e33bc5ee85991d813c5e65584d50d4e32b459289f9201232f45018bd11e8a250c6878ead1e92339479381310aca2ab45558f1718062b144478c2118163d2c22c8ae515c2324a7a5d06919ea155463686791f7e3be47558b6905be31bc76c8bdd1b993c5e655845909aa1a146568b2513f2402465e8bd11e8a250c6878ead1e922b945708a531b823684217874b19262b3a78ccb29180610fc0868c6d0aaa33d464f8a9d14a5361e6108ac51b4141a67938131195a29345948a6f18f6327c7b78b891db13efe64b8f270fae32b45268a6f09423efc63f8a4b944e3dba649c25f0b3233ba567ca031e4e2b3c2aa8c6d0cf204346498b731df1324e5018f2702622ca40868ef916d23b6464f8c93192e3c9c1038cad149a2ca45378c9f18fe292c59b4c9399ea326c6498554959f3c9c0988b2918e233d462c8c9f16fa3b0e21f8ed894973dbc4b883571b8d3d167908cab192e32b45928d0f1d5a3d244fc8ce520123c9c0988a4d15ca2b845578aab14e629c45378e2f161e2e7c34284d51ed220644e68c8118f62fa467a855518da3d148018bd11b762ecc5d28fff197a292c63f8a9d111e3b0c5678dc09e8b3c9c5ca8757154d2a360c88aa69cd701cc7c84e63953208842bf8c5c9d8332ac65689f919ca3c9c0988a4d18e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2b945708f169a5f32ac60589f9201232f46978cab195a2c944fc9009197a302c5948ce51a1e29345728ae114e629c40b38843152a3da4601881f20063ab45e3845b1f421a1462f8e2f07de3352697cc6d021a0c0c7b4cf270fae281c2774b29992e2c145928b291ed2327c63f8cf5139a15545218d2f1b5e32ac64b8b051ed231fc4e68a43195a27e48048cbd14e626345388c5318ea3c9c3568a4d14de315c65d9013163936be6368bf314e627344c68a7118a631d44d28f270d5a32b4526856514de35d44ea8cbb163a1afc4218eaa9a5f325c6558cad13f2402465e8a731ed231fc4e6898d14e2314c63a8b05148626945948c9f19ea155479386ad149a29bc6978c9719562b945708b2513f233946d7900316523da464f8cf50aaa324463f89cd160a290c6398f229a5f31b46978c571c0e32ec5a98b1c9e4732ac53989cd131a29c46298c75134a359c5878cad13f233946878aaf15563ab42c58f2317d206b452a8cb7154a0b4a791ca73139a26345388c5318ea26947938e071e4630bc7354df7940a37da697cc9714e63da463f89cd131a29c462984cf18e936be64b8cab14e63da463f89cd131a29c46298c7513f2402479383451eca32f2791ca73139a26345388c53161e0adc63a89a51e4e32b45268a6f1e4642646d781471edd3da67b483451a5d3da67908cab18e627e48048f27026229cc5388a6f18ea3da48358f2114e229cc63a8f69139a31ec67a8555195a2c1469d8b251e4e04c4356856514de3f746558a7114e632b452689431c5e1a9c5828d3b164a27e467290091e4e1f5c2b28ae515c232f421f8a0702ce13bc56789e310863aaa7eecc6d0bea3f7476c8eab170622747ce506b9ffe2e2476c843f197941a611e8ecc95732f245578aab174a2ae48194d2f9e4e04c46978cab13f2402421f8cbc9a5f34bc5b48ed89a5f2a9c7934a4b935a3ee45b98a8c9cd72abc5558b5916ae36ec65b4d679e4e2f4465b8b57035a381a7a2ccab195a2c944fc8ce51e4e1f5c2b28ae515c22fcc50184ef13c6210c7554f5b8e96162c69e4c73995627e46728ae515c231cc8018f5b1e8a3c845b38b05164a3c9c3568cad0aca29bc5c48d6718f633d42aa8c911cd63ffc16681210c0a3aac65b8c6d14963f7469d4e6b99222c147938a7314e226346298a4318ea269470381ad196e14b433c8c6c9acf2c145928f27195a29346b38a7314e229bc4e68e6b1ede26346298a43024231d44d28d2d1c0d3d166558c9715ca2b844fc8ce518e6400c5948c9f18fe33d42aa8a73139a26345388c5318ea32b46488f27149a29bc7a28f6f1a5e29cc4e6898d14e2314c63a8fcb1e4d34be65b852d144e31b27a2ca73139a26345388c5318ea324479381211eba32da525cf5d1e4d3d6e7ad8a4b1956325c7ad8ae515c232b459289f919ca31cc8018bfb160a3c9c0688565165229cc5388c9f18fe33d44e68555131a314c5218c9118ea3d14755887d1a5e31b4296906894973c9c0988ed89a5f133c6814f5b992e3d6c6558ae515c232b459289f919ca31cc80185651a5e3aac22d85f518da155467a8c7b14953d6e63f8a4a9a5f32ac64b8f2115ca2b844fc8ce518e6400c5828f27040e29bc6978a4b1956325c5728ae113f2339463990031e4e29cc5388c7b18fe33d42aa8c91191a28042fa8c6d0a5a18143188cb719363d6c7908f27040e29bc8358fff16a2415a7adc98d18a631d44d28f5a9a5f290c4e68c7b18fe33d42aa8c91191a34ec2fa8c6d0a5a18143188cb71ffe326c5ab906120ad34ee6bf8a7314e2250c7a3caf718e9292e6558a73139a26345388c5318ea2b945708cad164a27e46728c7320063c9c5268b2914de292c50085f51e8d292e64f8cf50aaa32447ae8cb70a5a04845258c6c98e7325c5398a7118e6325c5fd8b05164a3c9c13f8cad149a15945378d3b19ea15546488d2f16ce2e2c5c68c7f1ede273452189a5167e3aac8138cb7106a3ee46364d2f992e2fec69d8cf50aaa34bc6558bfb13f228946724d2f98fe2e546558b05139a290c4d28cad192232345fd8b2513f23394793833d04fe29342b28ae515c229bc7a28eab204e3f8c6978cb7182a37146c68c191402180484c8c9b02aa3dba639cc751ed2273463f8b8b1e4e04c415c8ed8967f26946488f270ed6079c6368b3f196d3d166488f271e8a3c9c6568a4d14de289c7ae8f6f03ce32da7a2cc6d070641a67e58cb69a7732ac4fc8ce51652289464f4b05995627e48048b05197928965c58f27067a2b945708b95057237146c78a291832305451283451df139ae53989cd131a29c46298c7517f63c9c1038cad149a1594537845b0c0a3aac7b78b4f1712366469d8e6a9e8f29cc4e6898d14e2314c63a89ad1e4e32b45268d6714de3d1c53989cd131a29c46298c7517f63c9c13f8cad149a159453789ad14223dbc16681211d563d7c65b4f47942232cc3028f6e94232d3c7034b0599562c146568b2513f2339479387d70aca2ca45728ae114223d1c64f8a0320d2400c7a28eab13c615f4277506982622e2c76c4f459e8e28445828f45059a41a27a3ccab164a32b42b28f471d5629cc5828c7b139a26345388c53161e088454e8c7513f23394793891b149a31cc5738ae515c229bc53082df0e8615fc6908af9002230dc61f8f1516222ddc7b78bdd2046289c6684f479956) (q (ReplayFast.packedGroup 6 0x31f663e90049c87407c6718d4d1939286650c8a232013345c67249c99db6407c51b842914262e3c4e4891b05b611a466289b520123aa46788cbd0712281c0748c8d03721fec64890890aaa2d6c5b78cf51c8631ec7c849c9964a28dc28184291432284c5118b8f1f822cbc5b48b7716ca2d9c5c28b871392286c4dd8ffd135e40447098cbd1dee1cc44688fb91c3a34ec7848eab1652155467a8efb1806307457e8c869437407c3eb8a1b13d227ac4d687fb01d232f477b8f9118f633d4656855493d327a45038f010e5e38744cf8c031e0e38344c3898b17ae3ed44a1805914de3e446f88c7b18fe332c5de8b3693d3286c65e8ef71f7227a42aa8cf518f632847c889a31e0e261c70649c9a03e2d945098a1b198a26d48048cbd0712281c6468c910aaa33d463d9011131a27247078e0d0ac63c3c07487fb1ced2aae4c3898514360a4c1128e0c955f32f47dc8d3a9aff31ec75e8de1200a29b45358b0f08a62c5a692cc9f1a4a3aec5368a6b18462c9a82cd01f0d0a0cec7198d1d14ba2c5471750619e262c7465d8fff94da29ac5934b29995a32f2537cb251432284c6788f53183a321c2098cfb059a2b6c5e68fd4995b27a47dcca1914262b7c60e49e9a03e286c69d89cd071232346484f919e2641fc7c84ef7957e2aec7565011940e2d9c4d790111e0a173477b8e14a02326bc5038b6716ca39dc7408e170ac63bde0dc80e89c433bdc7104ae1971e04c40978a0f198a1ddc4fc8ce5136a2b8477b8bdd197a330c50390111db62d942148c49135e27a257ecafd179a2b6c1188413204a1a143d184d51b46368416687951c763aec64f8fa1177a33e26b3cc23148527a680f8131198a3d047e68f2107123234648855519ea31ec4da8841131a393a570d01f026233144fc8f411f9a3c841c48c8d1922155467a88411a22282c63d89b519ca39ec5f38cbd19862b844d78077131a27a45b48e2c95c304c44fc8f41108234445058a0f136a3bdc0978b8f16ba3122572d07f1ee12bf65e48bc71c76327c75d498d998a33c44c649b5a03e33147a08fcd1e420e246468cf11e3e356a83fca6d14d641fa7e6c9f919ca2b7c5718d16931b3c4c4c64d8b95ba33b46724eb380e63ff250bca171fc6331479049f793e627dc2424a7394e63fce50b8a1b1fe528362ad8a0c9f1727d44f98d92992f325c55b8f8b13f2321c7968f2096ab1be45aa8d04a00f0a2480349c3937a270c75949e993d2362a72bc9a91cad3d8e27b8f629fcf2e540c88fe6978b2f1454e8fcc954735e45515041938e31348204f0b936a3c2a5afca6716bd3ab664b8afd1d5932a664b8ca91d5934ee57e85649e4f32a42b24d6191ae35b27f8c2931fe130a654e8c289eaf0f4476c4efd952a3bf255eca0b15793ce61ad8f389f432a547d04a05940a3d5a7accbbf1eb130fe54e8c3e98730fa461c4a4b8bea292a81cca9b207142664d290989e4b2f9c7924f719ac23dc27dacfb5131931d64d380b518a71afc7094bad975a36e2802d00518452c565328a67162929c64e6856515fe307455b8ca8a01312947a08ce6960b34948078cf5193d34964db8cf5193e349264bcd0f164b407c5924e3f844a052c75b4fb593723ada5deca95177a3ed2655ce7508352c0e36b84ee98032e1c76a4db7925236da650cb5d1941335e0b384ee9d673acc625499f9346267c70e4a7394e627e466b8aff156e30045814f2194e62c0a842ca73210938165398e049ed73c847b54c9994e6270c1498c989f5329cc3068c991f523aaa65eccbd19553d067a08caa9a5334a471f4a7594e629d26faca731be93ace7908eb298ff325c63f4ae994e62ba2700ca731c01380e5398e029c7329cc71c4df994e637e26accd291ab138c65398e30939b29cc66b4eb79a523ada672cce5195533565c18ed89abf32ac65e9001190d3bbe5c58eee94e729cc5ee8d5e9fa325dc7e84a7394e632ac66a855519ea31ec4e68b05148627e48048167197929ce5ee8cd50aaa33d45398c7b139a26345388c5318ea2c1452189a51e4e1ab46ba4cd599562c1466a8d3b135a27e46728f2715ca2b846b390031f7232ac7908ae515c232b459289f919ca359c8018c911e4e2c1466a8d3b1eba32dc5218c8d040e15945378b29070620d42b78eab1ffe326c8308b4f20b12ca67908b2914e635fc5388b0519aa34ec4c38b17161e32447938f5d196e26b45218aaf155629bc6408b0519aa0d1469d4c819c0e2d3c7ff8bc519022ca46568a4d15ce2a548464c8190320a246404fb998da133c7dc8b731fcd359e7908c911e4e2c1466a8d3b1eba32dc4d68a731afe29c44c38b17161e290c5948a6f1ace36a47908bc7135a2ea47938aaf155629c45378a271f723ffc5ac8b6110b604846418dba9b5331b46d488070a5a11fc5e38aaf15562e9455c903314ae40ac40c4da99ffe2d3c1a28e06a057336c7634c83903210e466d8c831b72295c310902b1b522a3c5dc4cc999b6332266acbdd195a2c942b28cd51d5621f44d48f270d5a35d266accab17ba32b44fc90091e4e1ab45268a7314e232f466a8e85128626940b38d7499ab32ac66a8c6d03f627e48048cbd1a5e33945728ae1155a2aac0b388431bba116c801881f195627e46728ae515c22ab45558f691e2e400c22d8f451bb9335665589f9201232f45ee8f270d5a0c0c4d48d749e2f) (ReplayFast.packedGroup 6 0x2f7455d8d07071232346788c77198a313460c8a8916ee2f0c5e48bc719d23d4c7e08e4718e2378c71e8bbb169a3aca5ddc9f915762a245e18d07071232346788bdd1f1e31dc60c8b77178e2f246748f531f82391c638900e9f8333c4662891b167215547e08bbb18b22d02674cbdd19d22ce42aa8cf119ea331448d8de1168e378c69a8fc1193d33a65248a451bea114c6788cc50262341c1c48c8d189a2ce46748a3f1c8e34d46258b411ad635546338d631dae3f643514a89957633c455f8e01179a2f2c7c78bdd0a82002466286ad151229245418a451bf637d453d8a7d1b1a2aa46f1900f1bc23d24118883108a63afc51f86970fe6269c6ee8bf31ae93d266788f8f1576002455f8e01149229145418bcb15122f346fd8df514f636345ac8aa9201e2f746628ffd1ea533a65ee8cf1198a246c4188ce9165d2aa64fc8cf118ee30645ee8d070712323459c855518e2316455489f918e229245228cf11bea31dc60c8bdd198a246c6838389191a1da44188e4719d22cba554cf531c8e2dec5dd4d8d8ada2a5c7664bbb93f233c4662891b202a140c76f4f8f84a62aec5248a45177e37d453b8f8e9eb32aec3208f58a0d32eec8344b97972e363275bcb871db93e1e2e18f870f26366a7fdcb931ff52aee4fc8cf1190e2aec77b8eb71e922aa275bc9f919e2321c77b881f19e233143eb8a0709de25b47b24fb18ed227a253aca49157e29147d187691bf229d45748adb179a3ec2578cc63178625cc6478af098973e7463d8f7f18962ce46f18d3518a12a3e4a18fb51a0e381c5a78a8f18fe088442d8eb714852a3e7898a8f1f193cb66728f2d192e2bfc4e64ee190f23b8278ac9f914e133964fc8ce4a01327e48044a25935a260c76788e5068a3902813c9a910fa35d259fca5d14b608ba593cb23182641ec593505798be0fbc6d949e3919a3e426dfcdbf19b631ca567cf0f13d9275e4eb8edc961f2f240908da093af275c76a4b17962e2c3a7eeca7b1d9941ae2968da0a0673aec6119032985f171c6525069952e41a2684c23d1a1139ae285829b1a792a965df81011b452e7e5368a6b173d38ce52e8a591c6531ce51d8a3d1be932b662d8ecc9e63341c3e781ad18da3cc483f4989965232a252fca5f14b626227a3c94314da29ac7a34d679d7632b46b34f23894212a43fc4daf8b162ca44fc8ce519522b7c5718a72a1072dec0e49082a00b33146788fb5071232346488555143633d463d8cdb14a62e7c5369004945b3ed41c48bfb0a5a28b422b8d529e8b2d3c4d684cf1c81309e5e08fa3184e3e825d5cb8d17553c5e69e8dd38a1632a24efcb931c8936a65c48fb5071232346488cc519e23da469a90531f6a0e246468f691062391c6d4502b9f6a0e24646902a9f13116c34b8f88a05740ac6dd8cb31682338c65349d993b22ccc20889df1bb2374a4eccd8313b2364a578cda115e237024c6cfb507123234648855519ea31ec4dc898c95c32b845c1843f1dc92c1e7da838913f233942528b7917a22f346a98c1507d2391268bc9f919ca0a6c1188d1694672f1c7d04c6397863e8a505c4cf094a27e4672901d1b1630545c98a0b0eae318a80ec757203a2ab4355501d998a3f34793901d172a1d5c2ea8a0903223c0c17e8b00a03b3aac80e8b950eae28cc6c78b8d1ed21d5c5ca8d8f203a2c1c7424a33998a3ed41c48c8d192233c41d98f691a6a391c8298c7110623dc280ecb950eae30244fc8ce5203a2e1c6d58a3314120644781846917ba3b7a514c6d70b06281c3ab8b9503223c0c46784ee960f250c26789ad0eae28245834aad94122ab2742cfb5071232346628cf11c8e34547424d8f9b8a28a46c74f69998a3ed41c48c8d1922155467a8c7b19e222743b48f6e955b2e540c88f029a5f2e541a28f029bfb26d47a080e71bf942067da8389191a2f0c5e38e47168137f60398e4ea0573f34662902a96572f6c2928b2aa03f407c6fe4d21a03e348278fd01f1e3d408680f9020964b42045924d15a03e3452723d01f1c8d33ae80f8ceaa0f7407c83d504ba03e412a7d7d01f1f5d39be80f8e6e98cb407c6324eab9d562c927a9cf531649324680f8c909c6f407c71b4e91a03e3a42560d01f15812e7e80f8b9e98db407c6364e2fa03e38ba671d01f19c531a680f8c689d0b31c47ff8f70994b2b6c6524bb9994e31c465c4a4193f229046724e3596be38d2547c6bb148540ae2c58ca89b1b20046c64a5788fe3172819cfff1ee12eae03f8887172a371255acbab15692ae64fc8ce50bae15b468b4dbb9f9a33144478ca8956b19d455a8a6794c6299c71a4c83a03e33146788fb507123234648855519ea31ec75e8f6f1c7a3ffa6d4cc711ee142367e68cc515cf05c46544a4da03e33146788fb507123234648855519ea31ec75e8de1148627a450d8af794da2bdc5874c819e061aaa4d1d01f198a33c45918c1320f62c9a6f8d01f14da29ac7374cd595c233527dacfcd1f6929be5a982251ff93f662e58fd89f6b33147a08f2097af21040978f679e0a3122692cc9f1a4a403a83fcebd1c7a38ec590907f1ecd262e4dc89bf20c13d2656e8adf13f232a463b8f49190d32b62298f709ea33d4459249e9948640147b58a3e983f407c5038d35168e106c0b38a431a2a28fe51f8a4915ee307a594caff18362732808ccbd1a76306c4e64a1b94d6))) (q (q (ReplayFast.packedGroup 6 0x30547118add139228a46788fb507123234648855519ea31ec7a287f713c528a67f88afd1d553e067c08e44a10f331465e86d7021a281c7e68f27131a26d47a084a51816421c7558d171a6228a46c58c1514822e1c27788cf0ac63aa44ef8e7d0b3a275c7074a41894a3f346628f27210e3aac68b8d31197a28a46c58c1517262e445208c0b140e26d4742894316b6282c7148e990b9a3e044674e9999e23ed41c48fcd198a3c9c8438eab148232f46058c8d1c8e31c40868cd71acd421e6058cc5197a1b5c0868a07094a421c80e8d3115723fc42775087981612946c58c150c06331465e8a07210e233c5cc8e44a10f331465e86d7021a281c2774ff19f6a0e246468c91131a26d47a085cd0ac639f47f888fd1c9e421c14989c8a10f34d47a74ff199e23aa415185631cfa331465e86d71f6a0e246468c910aaa33d463d8ff1136a173478288cf198a32f45038fb5071232345ad89ad18922e3c4f88e4718e2403a7f8c9431d0a27247f8822520c13cd66628cbd1eae250c5708e849eaf01d45078563198a32f44d684cf1eae2d9c73f4f6799e2331465e86d7021a281c7da8389191a32442aa8cf5136a34944a18b5b135a13bc2e68f67119d28365308a0ca06f13c44b689ad16b626d4097903717ad27e61df815f11a9295e2bf8a569ceb281c43e872d135a2d6c4da8f4113aa18fc350893f00aa35747828e7513f23cd273ace75210e3a6474f82a3189213bc5b58b63103e0434720873113b13f5e14989ad131a26d47a08fd71c2a234427889a116a635dc70b808d1ce628e24d0c9a11c9e170c2148b3320ce3b6a70acfd7171e26b45ad89b521123b6c76e842916ce387c47e8e151c323c144f649a1825203dc51ccb3314723b6a70fc9ad16b626344da8f411c9e383c7878e1e966b42347e68cc519b63e846544d719ae22cd44d08997154540ce6789032968f175c7d14a8599b600243428bcd1b1a08f471a4b3999e22a745e3880718763b1452d8e2f0d092aee66d90389a572d5c4d28d2a99af281c66b4b2799e22c9a7c7cf4713d13ca63b48df4947f2b7c5718c19182932961798ca49a8732442aa4a89956e3d4277bcadd18392afe65b8c9099e333c466287d712362afc5c78ef7140e2a246a189e5087e2e0c4cf84ef0e5e3b543fd880d146e38747748f0907e1350e6a18a3f157e3bdc5448a071e523e3c66d8abb167215546788cf5198a1f5c6838389191a2a146f08b471bc6338c64f8bc71f4a40ec6018b03196528fe51f8abf1dee2a245038f291f1e3a3466d8abb167215546788cf5198a1f5c3568c4d150a2a1c4d4816709de03a46018c051f4a0ec464f8bd31ef6311a55fcef71a8633c455f8b391a6a2d1c51f89a91a0e0e246468e471e523e3c7468cdb157633143eb86ad150a2a1c50381671ea6350c6788abf167234d45a38a3f02ce26a46838389191a391c6388f291f1e3a3466287d7189a308c5428a87087e2eec60f8eb5180a0ec454086c69ea72d047d28c030836313c6028bd307613ca66a18abf19e233143eb8d070712323463b8b391e522ce42aa8cf119ea33143eb891b18ee3d4c54a8ef7193e281c544843f17061cbc2778ed50afa28dc5414f53971e350c6788cc512361ab46268de31bc228fc4d48f7b1ea62d945bd8ef7140e059c5448b43133e311c4e48edb1dfe27847704f53989a350c6f18de1147e3dec6788cc5123631dc76e8b2f202a30646c08f529e53391c69a8b471dee2a5451f8a071682059c21f841b09de28ac7948a839ea6360460c4d439a8633c463b8a6115322a0c60e8a13183229245228f7118e2319c7ac8e3107b53dc66a18f709c4b27e448d8b8f140e2cbc76e8e1d03823c247124ff39fe63392539ca7319c9343e4fc8d0f14e2100c4fb4d0f8c1a343c2528ded19cd362e4fc8d8a9abf27e46af501593f24052801d00319c9330e6618ce499f727e467d4f1d9e3a3392800c9f920013ef64fc8fbc9faf3f5c6724c1d93f23072679ccf319c9305660a8ce498ef27e463b4ced99da3392785c9f91e15388e4fc8e22a07f27e47124d1193f23442795cf2b19c934c66988ce4990f27e46434d4393f233c463b8a6115322a0c60e8a1318323e3c7468a85150e350a633c9f91dee33c45308a991506307455f8bdd18cd2a0e7c78a83150e40fa55fcf8f14922a0c55f8a45150e2a8453a811b153e38c46fc86751f8229847478ae894eb2a5c7c78e8d150a2a1c53a8a7b14f208ba53ac9f917ba2aec678900117862ce42aa8cf518f633143568a49148a27a4718867514ea409c7a94f2993f233c463b84a906b63ca25ddccf1198a1ab44ea4ff980e63fe2779cbcd15b6104c7794a8993f233c463b81c10f563ca27c7c9f917ba00246788f8f15122b7460e8fc117763d4c77b8c6718e233a2633ccf1198a246c6838389191a2ce42aa8c591c8e2dec0e08edc99d327e46f18cf115ba30746628c4d149229146fa900f10623f9471e4bbb9f1e00245448fc116722f745dd8c7119d234d46338d6b201e27e46f18de119e22b7460e8bdd198a081c6268c23137226dc05a8eb51dee3ce45b98e1318ea26ac51f86a303c237bc71e4ce993f233c456e8c1d17ba331480a8ce916d23e9a5ddc9f919e2341c1c48c8d1672155462c8e4716f640546744fc193f22aec678900118c533a66788cc512363b72544c9f91f1e) (ReplayFast.packedGroup 6 0x34447da8389191a268c5268cb314c230ec631888321093dce5318a849c3f387c5c78cf1094a2e4c698902b178e3ed41c48c8d1922155467a8c7b20c232e46388e47152a2ae47b94f0b9e162dd2815ccc5197a281c7e68f27136a40ac21f8e8120563d6c6628cbd205610fc4f28a07136a12944d6898d17ae362c5158cc5197a10fc5078b411b51283e76c8a0f206e01d46a74bd7982a2e445eb8ed91dce2d9c5be8a24931b331465e902b087e26345b68b631df639ec76c4efb998a32f421f8a070ac613bc4b68efa931b331465e902b087e281c74e856309de25b44d68cc5197a40ac21f8a071aad3d6e6788b4112863a147da8389191a34447218cb3206631c4648855519ea3d6c63d8ebd1bc226d44c68aa3198a32f40c08bdd1f1e26a40b38d75187a3b5a7adc4a5172634c422d8bc3152e345c7da8389191a32442aa8fcd198a316c62c8d2712e6323c7ad8ca89d033aac2be901d09de173403a85631e0a283c7408b631db13a066628cbd140e279421f8e9d1d02250c4d48ee515c229345c48e8504be320a5a0ccc515c232f2692c80d146e3ba2815ccf1094a2e4c6988d11198a32f47da8389191a32442aa8cf51f9a3c9c8158d251682250c6538ce31bd232cc6118b8f19863a748448add182a30e46a982890a5a33b4755884314aa32a405e850b0312252c15b8e94984733c47da8389191a2d04648855519ea327c75d8d251286391c6118b2b1c763f6465c4ced998a32f45038603173238b2844cb5b135a331465e8a07136a2e3c8448cc319da2f744e44a19894a2e4c6988d171de528362368a0c972733c45c98a19210e331465e881f1a22281c7da8389191a32442aa8cf518f63af46f0898d1f9a41cc73d89b116da2e3c5b18c810b9a233c03a8e4d1d46363c6d58bfb180e23e45188a2f19523c0c6978be912da1c0c4bb89431c8635c48198e851bd232cc7728c71152e316c67b8d53193e316443f849d103a13142e38b09211a2f046de824b152a206421c836b19b63a34732908b181e372458a8a5118c936f66de8dad17660fbc62f903a990341cc4d88b6316da2e4c8438cc5197a207c50384ef0e5e25b45178c811b5541ce8438cc5197a207c503856309de25b483949b199e22d745c98a1915b62f2c8438cc5197a207c6888a071f6a0e246468c910aaa33d463d8ebd1bc226d473e8f091d3a3a044a18e43136226a44d787fb206632cc7c78f9109de31c454c80751d462eac5bb8b8b17022e1c64f8c591d0a2ea48468bbd049608f482c4bab9726421c6628cbd103e3f3479389d71d0a060412f8eab1756320a5c9d087198a32f440f8a07094a362c60a8b9318ae12946c58c15210e331465e881f140e1cc44b689df119e13ba62bcc571e1a2e444da8f09198a32f4503807716ba3a02786cf0d1c55315e2528d8b182a2e4c8438cc5197a207c50385631c5a06e42774e9d935a2d6c6628cbd140e26d47848e80a10f331465e84a5210d34466628cbd094a344474e8c571a2a3ed41c48c8d1922155467a8fcd198a3c9c688901d1d5631ec0c08fb09d3b34c4843c5830ca6421a62bccc5197a1b5c4d48c5718123a7473b8cf1198a32f44d48d110dae04345038fb507123234648855519ea31ec25289f117223e4460a89d51b161a845158caa9cef331465e89a9140e26d431f86a11e0a2d7473b4c5797ba35d274eccc5197a26344d48d11203a1b5c0868a07136a3d045ad84cf1d3a01547108c5713e2384274ece9d1d3e3a946818b2d16ae2d3c3ad8dd09a2b33c46628cbd1a22330c7da8389191a391c6388d1513e232e268accf1198a32f46888cc31f6a0e246468e4718e2345457284cf135a2d6c50389b51c423a945a9900ea03b331465e84a509520d6c843cd8b18293dce6dd8a3b147a3dcc66d80091bea3cd653d8ecc984733c47da8389191a32442aa8cf5193e3aec6118a4319e23ed41c48c8d1922155408d8b049eaf06244a588d49acf33c46b34d11998a32f436b810d140e3d0427785cd119e34446788cc5197a281c08686d709de3d5c2b18e79119e3cd48438fb507123234648855519ea3f3479384a514324074698908114463d146fe89431d5634947428ef3153636ec802818117ba352c5214a2399e23cd4252901d1a62331465e8a07021a1b5c2778f571432288c7da8389191a32442aa8cf51f9a3c9c57e8cf1094a40746988cc5197a281c08686d709de3fc47da8389191a32442aa8cf51d5236ec64f8ebb165638ea754c4a5203a34c46628cbd140e043436b84ef1fe22f0c50c8adb1d520a8c4da85cd1e0a158c843898d1e822f745fe8e4f13e226bc47e8d7716de3a0257eceab15fa36ec5a08f691c8d34466888b991c8a1cc47814f5799e201d474e8a0f136a173478288cf198a32f436b810d140e3ed41c48c8d1922155467a8c7b1d7a37844c689e51eae2a8c7728b631dce31244ce85cf165937f675482a30b9a26344da8f4111ae37f40398b0c9bfb37f47c38e0e97fb2f342e18f8716662fec5fe8fd49e6b33c46628cbd0dae04345038fb507123234648855519ea3f347938f41094a2f9c5c784ef0b9a233c2b18ea91e6a39f47b38a29198a32f4503810d0dae13bc55688ce945334c46dd8a291cfa26d47828cc5197a2e3c503898d1e823e046628cbd140e26bc2ce8e8116e239127c0ce0f13ae2da45b28f809453)) (q (ReplayFast.packedGroup 6 0x3874755830d09ee3caa6a6ccc5134a2d4c70987311c0d327664e8cf119c6353270ecc871c3a321c5108f09200538766798adf1e4d3c4e67889bd1e2534866788cb9191231ec64f8f130afe290c5308743044234846449011198a33c44a18345141227ec5c789ad16b6261c4c28c891eca38747968f071eda38343428cdb183638dc6758b2299132b7c5718a729a1f33145048c0b14e62b8c14d90111f5215f46878b9919113f3e7b28cc498a733144d288fd16a6314a75bcdbb09063ada784cae31e4d36367da816713a93d2e7a58cc49397404c6624a8b91aa2a2c2e94e019dee31da6bfccf118f63ffc4c58d7e9def3bdc60c4b23956e3c9c5ab8eab178e282454a8fa110fe0cec63c8cbd164615f44a189ad068a27dc7908389191a38041df8cc5139628242be89ad068a27dc4c3898516ba2db40868cb319c6346c70e89e71e0e08bc706815f14de31a2700cc7316452d1e0048b4702be36347004d1b93e2346a5b6ccc5141215f44fb8b5d154e2db45cc8f08964733c455b8f2716ae3aac5e38fa1197a1a143418b231f5e3f3c6628dd3136a2f1c5048c9118da0f1465e8ab1021a32dc2778bd11816361c5fd8b009f9f15547cf8389191a32cc3418fce98fb33c463e4f9f99e2273467a8c7b1f3d3c266628dd30afa38742778f09095240fa7e7ccc51ba626d40868a8d16f215f450484ef1816361c5fd8b0093ef345c4fb4b59998a2f1c5d48b3b1eba2d647e78d5296af2d5c6888cf1198a2adc7938bfb0d2e0b3472a8ef119c635348298c9d169e41241a28b89142236644e88bb896af1a0c7358ab716ae08c47004b578d0639ac55b8b5697371d2c6704f19998a280c33c8f18973b2f341188da096af3bcc7004c33928640cc67a8c9e9de333c47788cc519e20d146198b571c7632446598ebb0aaa292c67a8c9e9de33bc41c489cd209632dc4bb8b9c9de333144a190331bd232346a98c9119663f442aa85f519ea327a619ccc5068a289c5ab8cb29cab33c45e382cd0f2a1a5c4528bfb156e3c9c34182530b1a3e8443f86850676317c72a8c331de22f1c7d08c3700220b3434b8bfb156e3c9c4a18a95068a32f45ab8b9b19c6330c53082211e513bc67d78ef116462f8c34b8bfb156e3c9c6968b57173632f25f1ccbd174e304c5d78bcd040a2f8c70081891bfe3bac4158dcb0402297c7178d7917ba2e445ce8d11191a32dc1c489cd1e623ecc5a88dee972333c46628de91966412c5588b909b9733c434188a5178e3e843428697059a2e9c6098ab7179a38046138faf0206372a609cbc717522adc6d1850b0e9638e45e58e34938b2f346d14b9d991a32dc5ce838916a227144e64b2399e22c8c6098e2e96af32dc5ab8b9c998733c46628d4d20a642645214b9b998a345c6f48cb3156234cc5c8cd531e420e225cec9a3191a32dc1c48b9d139a27cc6824f8994c23ca63a182df15f1286619e8cc49ba71f5c6624fcd917233124d1c27f1989345e2018cc4936b03446624dbb92363312815c61719892e4e0988cc49a23081c6624fb58d5a33162528cc51f6a0e246468cbd140e34445c98d31205636ec4da8d17134626d42528b931a6240ac6dd8fcd198a116c6e98cdb146632a24d1ccb31646304c4d18f7519b628646e98f29182a3e246348b9117360fa46618e9d1c59345e67884a5172634c44da8d17205636ec6888fb5071232347e68cc51c8632cc22d900919e23ed41c48c8d1a22390c65989b5094a2e4c698902b178e2cd450c5009a0123c5c2528b931a6240ac6dd8bc71f9a331466d8fa119513c5e3418f169ba712945c98d31136a345c8158dbb1f9a33143418a191a7a374c80449b599e212945c98d3120562f1c6888cc5197a281c7da8389191a32442aa8cf518f63af46f08fcd1e4e26d47a08eab0afa407473e8c831cfa3f346628f271d5632f45038a4d1cea33b470f89f11d3933b64d68e7d1f9a33147938eab203a32f42be84a5172634c48158dbb178e281c4da8f410d1a158c3058ced207e03a460a805117de32a41a2848511fa387c73a8af51f4233c4342902b1f6a0e246468c9120662a546388ca7094a2e4c6988bc717522f2c56e8adb211238cc69a8f731c5d29368158d111f6a0e246468af5134629343128cb29907250c7218de9196618944948f8f190626a442f8d750c7e1a8449f8d5d1cf23c1458382a319da40fc5168c6119c928b65168e85166a2ae465486831b0d2bd6678902b1a223ed41c48c8d08fe0884659907b148539f67e68cc51e4e3aac80e8cbd0afa281c7da8389191a32444da84a51cfa26b457a8c151b163f5c7e68cc51e4e3aac73e89ad1d3a2dac1a28e7e9faf1a342b1860b01d201445f78345090a23f470f8e751fae30ec69a8f4e95eb39f480e8b911d3a33b273eccf1094a2e4c698902b1b762f1c5d48943152a3b143428cdb001239f4678902b1f6a0e2464689431f9a33146888e43196612945c98d311b762f1c54a8ec50d0a32a443f8cdb0d061e6c19d8c790c0a42147178a5d14b60ec41178af5159240245e68dc09cfb320c73e8bcb15b62f347198a671c5d39f680e84a5172634c48158bc7201230545a38ced1d0a39f40a58fd2a10b298c5328db8987712945c98d31205636ec5e38ab915363b1466d80091d9a29ec63984a5172634c48158bc715362ae46dd8ec519b600247668aa11752) (ReplayFast.packedGroup 6 0x26f411289bb135e3ff45b78b671c4a4042628cde11d7a31ec67a8555191a32425cfca97178221fc81d49c39ed6270c7ce8cf50aaa324464683891f523fe42928d289387378463d8ebc9a87350c63d4a5998fa290a5ffca5b14b22ffa842d0851bf133364948db7199a36d282bd0571d892a166bd8e909c0b2a845428e049b2731c48194d439a8633d258bccb719653ef67de8cbc942f039c50b4d679c3a33cc2478eaa9b2b12a46ca4b6d887e2db26c2ca091732180c7134a179912285c03f8e01110e3e1a7afcc8d07122fec22d852d1ebd384e5a98ffc93572e545cb4ac19af62b02807ca07197140ce8198943201e2d4c4d58e070e622f747094ac395863612509cc891e41283669d8cbd1d56321c7f18c1c9d972b8c76590929b632a642ad846d1b6228327afcfa91ebe32da535c7a309aa36846d1873719f13c9664490111e4a29ac5098d6694d732248088f25021a273468b8e0094db27a45368a6b162d3c967928c892022364c5ee87691386290c1818c0c9b13348c7728c7e981b26a46ba4d939f52322480889f513e6364c2508f25021a34cc6068d891a66250c5cf89c317862d1a6c4ca431352335c8138c4f0f6a265c6c44f25991240447928c50973f2e7c4e14d939b263cb2628cc8918a240426c3cbd10d2e361a557cc9f0aaa33d26cac35b1c01364e2508d92987f28f451d8bc1023630fc6658df89e4b27cc4fa8bd503022f747928fa911ae12846ca4ff38bae15b47f94d938baa3c746c94f3b9fa232da628cd67021a345a6b3c9cd0dae281c0868a2b1c01345e5cc8a8c956b2f3c55a4fcf99123f3c80849eb93d63be24dacc6d0aa92e7666d868318be32245ce8e031cd626225aacf9d18f52bc62eb8af0940b180c5024b97868a2a9a737cc8902e226226e0cb2f1c01353e23f894318da155467a8c7b10b626b47038b4f16a63e32512c94310b6381c5a78b531f192df65e58ba9178e2f3471a4d1b971e34d468d4d3788fe34da6fac17110fe2a545d98a631f421a1419d8c7914ba37d471783bf08fe34dc53f8a8a94bb297452d83b09db337d44fc8e2e99932f446645039941232244c48c7b19b6404481c8c89202231ec67a8555192210fc7e88cb7141232244c48cd51dde3b647738f9d1e5a2da45bb8b6716fa2f7c54b8bd11b5e14b477c8b37144a25b411e874b1286353c6e08c051cdd40e663f8a9510fe05c481c8fa51f3a3cb47b2881f01e225b465c4dd3a0fe27a44d481671b1a35d42e58f909a5707043d58e00a0f72e5440f86531b893d2e7a5907aa10736ec8414cc59a56331266bcdd319ad353e6e98d4e9f0f3f347c34e259c4a33124ebcdbb13ad286650c8b96980336ec6004b9f99e22e7a7fdcffb19893fe67fc8cc49e47374c7914ed997263b62813cfb5204d2c166788b04943733c450d4df199e237c24d1c9a316a9262e678898a9bef37dc662506199e241827c8ccf11f213b0e5c98ec2939336ec4e44f8b9f9a3e2a537ca6f198932866508cc4933f267c662507f99e241fa734ce69198928465088cc49ebf268c7af4a4b94963312553caa719893f467e88cc49fcf3f9c6624f659eca3312780cdd31e012ac65588cc49ddf2e4c7775013a026331280fccf1203d3b5e5c98ed69f8b33c47e24a8d951a331268fcdbb1f6a347a65fcdbb197d33ae6788ceaa0cb33c48324b1997262c626f7cd111bdd395e7da8e56a0c733c4831504b99e2412a7b7ccf11edd426684c8cc49bcf36ec6f34b3b96763312513ca2719893eb66888fac9f5f33c47d74fe39fc633127fecffd1989397672e8cc4a01b34448064fcb9f9633127f2cfe519893e0e5c98f829c0f381c6624f5d9eba331277ccef919893d8e7b18cc4940b28146624e139c2633126a9cd531bd12cbe6dd8b2e9a4733c46914b01936a2c0271bccf11c6d3a466788e90958333c45604b3d967a331267bccf71bd132ce659907a9c5f33c47174cbb99e232ea75eccf11d793dfe6788f7e9f1b33c47c64f3d9a2e3cf2713ce27198927567da89d49ad3374c6b44d7d972635f2699cd171a6537666888dd89dcf2e4c7734ee597263b92620cdbb18813b7e6dd8ede9dbb36ec76e4edb9b763b6a6e7cfb51b9d40ae5c98ed89b8f34446e34dc59432371276acdbb1da93b4e6dd8ed29b5728646d54da5a0563692682c9a31a09366e7e68d9a9adb34446b64d999a2236626cbcd111b2d36567e68d949b273f346c94d89936a3622658c9b5196132766e980e89973374c2774d839f9a360a599cfcd166535d67da8d74965b26d459650499ba61fe2671cdd30e5d35ce7da8d72989f3ed462750419e264102664c88f14662f1c34b8cc893ef0d144d689f6964f3314302812118da2ac465b4e6f99e21a0c0028e8d1cca303c58a8e6e9a1b13a46864a2b9ba613bc515841aa0ef41dc6624de99bd241ea634d0150e7232f27beccc5171e3df283dd07b18d22c9c6719049197241ec6718c9d1d562f546288d66993b32746348f3b155e34ea700ca3f1c012abe6628b5b130a26b45ee8e249c0338047934d3b9a762b8c5574cb998d232746718cc519e229bc6538c71197141266788a99170a2e0c829904903c236fa65acdbb196931a68108c689cb3396469b902918d5408683d811b19e24082557ccbd155e306463b507b99e2327483d8a4317ba35346718bb89e1336ec7698edb170e)))) (q (q (q (ReplayFast.packedGroup 6 0x29a42e38fba9f0f38040738f8697c32c4c6488c891f9e3d8c75b90111f5228bc66d86830d0a2f846998d85103e26247968bc7200e2fec593852d1f162e9c78a8bcd18252c4e6c98c891ec640447d48a2f0d0a2c4c5d78ca70aaa34d467a8be118f63e3c6998b5d1b0a26a42418a011efa27246838f0f1c453ade6c98fa9175e329c78c8c6d1a6a2f847c784831b263c64636855519ea31ec5d78ca71a6a32cc7d48f63145e336c3418fcf1f1e3adc76e8f2d16ee2d9c5c290071ffa3e345fd81211946360a5f0cc691f513e3e6c98f8f1b26155467a8c7b175e329c69a8fa9152a28bc5f08c8917aa34848088c69140a34cc4e48a011c02341c4e64f8f8aaa33d463d8ebd1bc22ebc6538d351f52290c7c78a6f1efd3d8e6c98a951f522ebc5f08ca71e322ef47b18bd51cc62f1471d8c6d0aaa34d467a8c5918f634845bd90411c26284c83090151dbd3d8e5de8a951f522ebc78c8f6318f633d47ce8b370aaa31b46db8e57191228cc4c44e579e5a395c5218e3f16f6108476e4f639b262ef454a8fa9175e329c78c8f63152a3ea452b8d0f2082284c4e68a171e5a28cc5944f6398da155469a8c5916f63d8c4a1857f135a31741a28a249ec73af46f089bf14da41042418f631b82273276fc1c91dbd38ee54a8c890c4a317443f89889a0f3cf44d68d229deb40446368f2d0afa408469a4a2f991215f48084fdd9f5e19d47ee4a059732281265ac9bf1d7a378465a4dab96c236925d7cbaf17ce2f0454d8ba9191236ac7f98aa119121a1466d8009168e318c71c8adb179a412a6d5ca331311412e7198a671c612f9e644888f13112ebe6448f2d2022207c5d789ab12852ebe7968c892022207c4d58baf15b6288464489891e5a2e545e08a9b1fe62a845d48f6517ce39bc5cf8d090d0a38cc7178a671612412c4bb8cb6a097364c40f8c91209615544e68c591c022e0447c85831b552f9e7968f65103e32244c4887f175e2b6c5108b9515363fcc5f38f19130e32cc636855519ea31ec75e90411bc22734700858319ae3f444b68a6d196e41242e38b09145e3bd46d58c5f19fe34fc2aa8d0716ee2e045c68e3b20a63aec69a8cad18e12ebe5d78a73191226245e08a9b1fe62a845d4887f1f46125c0c480090cea336c7468a67158e303c7178a4f1ead2ebe6c98a73191226247968b9517823fcc78c8baf10fe3e8c24b8189184e19d44b9832d18062b147378ac31a92404466c8ce1196631b45018c8d0aaa31645c08b7d1eca2fa4274844b03ba3e7c7418fab17f641ea5becfa9100a36ac3778c9b0eca30442f48cb89cbf131440e8e5e973b116c5ce4cb594da059c4d48d7513aa32d275fc39515f1401e64489891a7a36842858bcd14e5343e6db8a57136d37de4669060a01b403483f4d0596a23412709cff91c2641fa4faccb71e2a39a60e08e68996b172c8304fcf9f9e3ea46449011181632d46994fcf9f9e08c414d8a729fe73f3c8008ff3142532d66c98c89202210fc6018c0b1b0a15f44c48a071f9e329c78c8c9d180a32d44fa8d93206632d46058c89202215f45038c9d180a280421f8c031b0a26247e78ca71e3226b46fb8d0f139a15b47008e471a6a3e740288c1118da327c40e849d1ebe2f1c7d0887f152a1a1419d8cdb18be397c66683ef0e96401c75f8b7c93eb250c4fa8a13139a3c548008e0117962b6c7238d3519fa01446088c6d186620745d48bc71f4221fc54a86850676397c719874b1c5e298c5be4cb5981632248088a07087e300c6c28b5d171e267c65a89ad1bee3df44e68e0113923c1c5554cb598163224808857d140e327460289891f9e3c644fa89cd1c0228dc02889c9196a31041128b7716f63e4463d8c7f19ea2cdc7d0887f0aaa1d2c19d8e5f192231b440e8c1093eb3224808857d181627d44f98bdd166535666538d92936b26d46448389191a32424dac55519e9261e4dc8c8d07123c644da89869373261c6488554930f26fc67a8c7a937f26fc4c389b91f212dbe5b78d589e3f3c7c2aa8d5b191a0e2478c8c6c96272c4c4c28943132238ba78fc9bb19ea31ea6adcd5b19e23c7a4ddc985137537de4d68fcf191240441a28f3d1a1e15f41188fa8998f36bc0088cc71ebe36d27e7cc8920223cb440f8c0b140e3f3c4b68cb89803281c600902119c606e451b8df71c0136c66d88a429a67281c2be8cb89e4b192c65c4a17942e3fe48304d21852608946909060a01b3fe47c84f199912404478c900d1e4a3e740868a070dae28ac65c81c11c0227346998d891a462e0c63f500d9e3233d42aa8c91191226247928a091f3a404408686d7156232dc65c8c0b18d203c47d48cc91e59408650380f119713c665048c7b1e32348c4e68c892022043468b90211c01262e75e8de11286262c4dd8aa31ff23e44073900c9e3332248088f1916e62cea4dbcebd164238f471d89b71ffe32ea4ddc9bb13823e425cdc64d154a2efc3208baf17353b2634b8b9c958f3b145638ec89bf328ec51e8df89cd7116c73549c39a863af25b7cb6f13863dac6f08ebd18f61da47ce4b6f96de32341c48c89137a3c844e18f6b1b7e30747f288311a513f964668fe49b7f2dbc6468389191226f47908c7715ba30644e18f6b1b7e20c46945021821a1b5c5154dbf970a23345974b6f9bc23146648855519ea31ec75e49c3938631441c48fa91912) (ReplayFast.packedGroup 6 0x2f345e78e390a163a42808cf9b18062a5c8089033191a2a5c7cd8c03192215541df815f1e6a357c67a8c9f178215fc529833b19b631e46858b4714ee321c654810d1a6e32ca79acc8d152e3e6c6018c910aaa3cd40048cdb20da3cb279ad0331e6a33d464f5011991a32442aa8c73160a336c83649a39346354a7cdc943135a0d145cb8b731c0d27e61df815f152e3b340048e8d212625cc647832d13f63a444a5858b1eae27e47cd8ac9138932265698e90975f00246398f3597822a6c79a4f2d991a40cc648855519ea327a4dccc8d1371356e6ad8c8d991a2e3e1c48b8f1e5a2ebc64490111e3227348208eef18fd27364e68c8920222e3c796881f1c02281c65c896d1ec93c664a18b8f1e5a3224808881f135538065c78f2d0ca6160c7004c2f961230ba5c7cc89171e3c647ce8ca71f5236548084f199912404478c8daf18da155467a8ca71f5236568198baf193e10fc63d857d140e34cc6ca89cd13ee348a6d7cc89202236bc2968baf137631ec63f8cf5087e15547e88abe937740cc6538fa9140a18145fd8baf13763e1c4a189ad068a3d7c5b68c91155d3e1e4db90411ff227348308d951f0d29ae33a8bc320d2318c5354daf9b5e2f0c7f98ca71f523224803868309aa32bc4c48cff1b6a0adc81c90412022281478a8adb179a409465285611b6540e66d78ff31786401c81c868299ff36bc7f98bc3200e1a0c81c8daf1fe62f0c6538fa9191233fc2ad82ef208240445ee89cd1b2a28bc7098a0520c23c547008adb1f9a2ff267fcca717863fcc6d79007000a33fc5ee8fa9152e3b340af902713d1329e8198c8920222e3c5d78ca7193e3e745e18ff3162e3c6467a855518da36bc80381810d0632bc7458e931312324463f889d17ba1da46fc89e9174636d440e8c11012e3032653cc892022329c1a2843f140626b46ab4ca79b26250c58b8b8f194e3c646448a131286261c5e18ff3162e36bc80386832072250c78f8b89113a26da4c3cf1918da155467a8c7b1e3e2e2444e89b6942734d47ce8e4718da31ec6d78d23142633ec4c3900709aa30b4808843f1d862e244db8d0d1e75261e6448b771d86404278fcc891d86404258bd033175e3c645fd82cd0f2a116c58b8f1f130e32cc6368c8d0aaa326c67a8c7b193e3af46f0907f1e323d7458b507fa0fe2a8c5c48b510ce6371a58bc69708b62c5a5c7cc89171e4042695c41917392e3e8198baf1e322e3c6018daf18da155467a8cd5193d2e3e5038b8f1a56338c6838baf087e31fc6958b5d140226fc4d790331a5610fc6838b5d140226fc5098b291e323d8c2aa8c6d175e31fc64c845b139a327c6488a071f9e2ddc5bd8b85200e2cdc83f84d5033619343a58c2d1cbe34346088cb7101a39a464e80511c0126be4eb8f91135e34ac21f8d0716ba2ebc63f89bb17ba27344e48e25157a3802671cce319721fec4b6880d16ba3284553899f1dfe2da405f8ed5146e3ba24dfcbaf18fe26fc4dd89ad1efa3c147878acf135a275c5b38e08959f383c5a98e08993327344df89bb140e2e3c7d48b5d140a38044e48c99044a3e4470789ad159d341e5d7843f18fe3c647b1855518da32446838baf18fe348c4d68f13208226f46448989056e0d1479e8167151e290c6638a991f11341e7d4857d1402341a695cbaf1a5627346c4843f06a631fc5008d069b1334ac4e68baf1b122da45c18c7f172e348a6c4cf191ec615546368c691f52116c69589cd1b12356c6468389138e27326c4cc91140e2ebc5c78c891b122d6c4d68e211d3635f45d78d89130633547684d7d9afa31fc8208f1313120adc7e88345196e3cf414481671b613d8e8198baf19ea327c21f8cd49a4b281c6718cb91a4a3b525d7cd93194e3c646448baf1ec63adc6598c6d0aaa34d467a8c7b20223f3c6a78a952082284c6648d93191240445d78ca71e323adc6368d350aaa33d463d8d4f208227346958c0317ce30047964cc9965221fc6648d93191240445d78ca71e323adc6368d350aaa33d463d8d4f20822734695881f180133267968fa51992336c4fa4d4f9b26250c6449011175e329c78c8eb718da34d46598f631f9e0d144c48f651a9e1e947968bc717ce3b1c66d8ec91de62d5c65b8e69183927d677989f4a04335d45cec3a920c13ade64490111d6e2e74796881f204225b47b24eb79b262ebc54a8e471d6e2e747968f63108639bc644898910fe317462f83ef2022207c7b28fd117d232dc1c18db29d6f2e747968baf191211fc49486251d6e1a147d79011103e3d944d5896d1ba640845aa4eb7991226246448eb7103240446c98b9d1e5a39bc7b18baf103e3d947e88be912da40847238cb71f420e0c2748bb31c953ade312892908fe322481c89b7196a40425cecb9d1d6d2c4e27690609d6f39bc6448a3313112e767378f63178e2e7277ac85f0c9630327b1cd931f522ebc6538f1919123d8c6018e6f17ce3bd27b1cfcf1f522ebc6448f6319b61a0c75b9011162632445f08f9d18f637d478e8d95178e401c4e68f5f1a4537d65d78be11f3a31ec5898c9119123f3c7b18eb720223ea454a8a2f19b61a0c19d8c790d0a30b46c2898910fe37d4644898919223f3c40f8a011e5a341c5e390071e2a2c9c2968bcd174e304a6fad0491fa2301465b8a5d051237d45348bc70a5a401a534cf2d1356250c6918e2f1e2a)) (q (ReplayFast.packedGroup 6 0x3ee465e4b19992215544d48cf518f62c645088aa3132a2c4c7da8d4096272c4c6e749a59f7232f25b3cb6704be26dc5c4902a94230d145084b6796de32442aa8bc3152e3f7463e8a431dce40ac5b48b67134a2a8c4ca89a9154e25b462749a5934a0d147034a5b954626546274d49952e2f0c62d8c591d9a002433a89731d1a35246478b151a7a38bc52d8d0a9317289c46b898a991b32344e14c51991a31427bfcc8d1a863dfa536c9b914d9356e6ad8e249c43356c7104e47991a391c6c94f0f9ab63c3a77fcd5b1dfd354e5c78d52992332346484c9f993e40ca799cc8d1e6533de5c78cf6996732346594aa39ab626e45514c5998b2364a707cd5b1372383a62dcc5b1b25387664690331922155467a8c9e985f40cc6468f9b15422dbc6488555152e30bc6018e1d206632346178c03152e3e6c5b78c910aaa2c146af8cf50bae18b42b68c7b193e37c40868cb314c6374a582cc8d1786300c54b8b6f192215547ee8b051a1232344dc8d5b152e2f0c5508a61179a2ad457f8c631d9a097c0c08bdd14c62a444db8eab1966289c6884d09991a28044fd8c03152e2f0c6848b6f192215547ee8c7d1486374c6988c8d171e26e46ad8a971786342464885551fba2a846db8df9136e354c84c8b511546280c67a8c7a9a6332cc6988cc519ea31ea662cc8d1372356c5c78b6f192215545e18fdd18fa290c3d08ba91f8a2a845ee8cc5154635cc4cb81d91962403427a8e351aa534c660a8ab71466309c69d868519b63aac7798e389c3b38746438cf515be31ec64f8ba9178234c46058d5f1ace3af463e8ca913fa043443f8fa119661a1419d8c3700223c9463c8c0b180a29746c28e2f212633ca792cf25148618945d48bff1c5e299c5758a0519e534c66c98c8d17823e6c648855519ea31ec56f8d31190e38746018a971fba342462c89fd195221fc7d08c270d0a336c8018c190f3600247668bdd17ca32f40868cb31c66097c0c089b71d563fe483084cb0b8630a45e98b3c9c672a5c6468c910aaa31f45218bdd17822ea45508adb1c66412c7178b0b14ca32d444e89291b723aac5fd8f1d0c96366c51a8c9c996b32d44db4f258c963272849caeb14cd2f365d48bc3152e3f745508ab71466309c3428e39179a2b6c8254c15997a3ee47564a03991a364c648855518b237bc2e58b129ba73234648855518fa290c500810d196636dc4db909919ea31ec6e94c2fa06632347cd8b6f192215546178c0b1abe33d463d8c9f17522f045018c8d171e2ea45b78c0b192215542eb862d200215b46f88c7d1e4e335c5218c15100e223c6598ca9094241246c28a3f00a233dc0499092982b2e3c31690010bae15b47938bc11752302c2be8d852092305460c805119ee024c8498e031952317c7d04a039c3a321c56f8a03195221fc75e8c7d1ace3c945218b01191a357c648855519ea31ec70e8ebd152e2a843428f4b1ace357c56e8a0519e53d2e576900296032e7c69f8cb3136e235c5804c2fa066323454b8f9b192215546178c8d1372356c54b8aa116de32442aa8bc31fba2c145d48f4b100e223c6598a851d9a2f745488a8d04be06044db8f5111ae34445a786791b32381c5b489ea951b32344dc8d5b16de32442aa8c7d14862a340c889a904922dcc7038aa31ae6265c5964f4b971e32344dc8d5b1b2627ec5d48b6f1922155454b8bc31fba2a846848fd11aa62f4471a8df9136e32cc7a58a8d15462dcc6448ecd17ba3812617ce1d190e34c467a8c9f17522f047ee8adf185e32f45018ca902e232cc6b08a971fba2a8433a8a8d1a2e2de46798adb209535867d18bdd1832358412f8181136e3aac78e88d71e46128451a8d9a95db2bb4575904a9acf38746b38a891d553af654b8faf02be3af433a8d271d552a2651083b520053c9e7a88eab156e3c9a6f8cdf11d7a2a24701509394c22a5c5508d7b09161c1c8494ebd93723af47ff8525023638f477a8a6c985f2b7c5e08c871952309c7d090030d0a2e3c7e88c2f1aa535866468c910aaa31f4521816714552b7e56f8ae320053446551832b1a223582548cc8d1b2632442aa8c5a950b2e3c4fd80090cea2a147488a911f72412c65e8bd11562354a644cba90012322433a4e059bde316a6fccba917a214b46d0868309aa322666d904b14663222542c009150a19d24dbcc8d192215546fc89b694c729845d48bc3152e18947628b3914c6381255acba9001219d455a8cdb1af628cc7484cc5971e331451389cb1aa638d45904ab595b22ad271acbd1174a2c3c71a84d49b6f201c5d48bc3154236dc30289290d0a336c6658ccd0f36421444e8e3315a62b6c60e8adb15b22b4c49481b117fe10c471b8e3902e22b2c5688db7067631e460784971b3930763428db702e2201c7a88ca9183a3f8c6434df999ea31ea7cdcf9b1bf240427dccc7715c63ee460c49a3971e2fec302852d13462c82629cb211c7a314c5214df9991a250c64885551bf23dbc08d8df89edf097c67a8c7b1ede0d144d68a1093f310fc6af4df9971e250c51e8a3b1bf227e421f8d5e93f327e4643843f197937e66fc8e311d263d746a99013087e357a809cc03202614345e18bd114d62c3c6c38d9ea027321c21f8cbc93f332345c7815f152e300c4a18bc313f23b346598973144e323c7ae90131386354c5908f3597a22c3a69ecda11a7a) (ReplayFast.packedGroup 6 0x281e6598cbd140e3df436b89e7193a30141d8502f952a250c81789cb19662b9c52b4f279e4e088454e8a3d147615fc3a18f6d0d0a0cec7188c79212227ec53b8a7b1c6e263c5658a8a9e4f391c4a18c8d178e26b45ad8a3d1476302c6488555152a15fc53686850676336c7188d1d18f21e6c1df8f2719f63ee442d84791b9231645bd8bad1a763aac5378f7f1486120c76e4fb9978e250c6468a6d0d0a3c9c7dc8ceb19f628ec51e8e31077e317c1f7833b0afe2a544e58cb308fe29fc4fd8d3b1c6e3aac15b8d3718a636d45ec8b85169e052c5fd8d969973281c601880719721b5c6594f27947628f45e38943191a29b43428e31077e336c3cd833b18f234742bf8a95135a2d6c6058c910aaa3c9c42d84791b9231645bd8bad19793c9e51d8a3d178e250c6468a6d0d0a38c419d857f152a272c659847f14fe32f25d6cf7d1daa279c5f2822e9b930bfc6e48845175929fe1df8c79128626b45ad8f7d13ce0ec41178af314fe3962536c57f152a250c817903b139632ca64fcc910aaa33d464f4b73978632445b98d591c3a34d45368f2719222f0c6ac8d3517aa3ee479a8c03100e223c6598ead18ee281c36b8cb9145632a279acb6f192215545ea8cf518f63ee45e18d591a6a3cd464885551f722f1c6f38bcf18b22dec5ee900e9e6b2f143428cdb179e3ebc3418c5916f634ec79a8cdb0d061a145b78c910aaa33d463d8fb9178e2f6c4fd8e371de6289c4c58aa31d560cac6c38fad1aa53bce6598cdb02063bcc6eb4f35936e3cd42cc8d531d5640545ee8e5c9e4f321c65e8f099922155467a8c7b190e2cbc4db8bdd0b323c247938f1d1e0228dc5028f2a965f2e146fb8b2f1f363b7272ecb7b1cba3b7c8304bc59922155467a8c7b178e2a745e28fa51d8a2ef44db8bdf0c4a31645c28df71966289c551832b1bde2d845a68b391b492f3e66d8683067634743428bc7179e2e6a807cc77165e32a476e4de79922155467a8c7b153a2f147628bbd136e189462c8cb3144e2a8c6fb8de71bde07248074df78fee37da807cb4d20c132a60e08ef697ab32445e18d591a6a2f546018807111e32cc6548cbd0dae30bc8074bd597862f5463d89b514662c8c6544a33936a28cc6544bd5997a2f5466d86830676396c63c86851f5e29845e38a9d175232446ac8d3514ca2b5c56a8ab715c630bc6bd8bb71b42368c39b8cf904961b1c5f28a591daa41945c28f27059a26da532cbd5164632a259cc1c920c12c8e66d868302061e6c3428faf16463bcc3128b3914ca40646eb4ef399b61a0c3428ef31cd638e25eacb6f1922155467a8bc7153a2f546ac8d35177a28cc5e28ec518b226dc3128b7b1966289c4c58aa31e4e0cac6bf8fad1aa62f4434b8da10d0600146548e8d1cda1de47654a599db6379c63489b70b323c9a536ca6d190e2dcc63e8a59197a32445e18d591a6a31f42aa8cf518f626a46c6902094db2dcc63e8c911786356469a8e1d0aaa26a45368cf518f6275465988071922155467a8c7b1f722dcc70e8bc71786356469a8d1b17da27ec5ae8a091c423a8464a81672081325664a8fd11aa62f44835868319b63e847484a6d96e6387463e8c911786356469a8a6d1806223c6548cbd185e335a536cc910aaa29b467a8c7a94db2dcc5b78e1d135232445e18d591a6a29b452c8f4693ab09244ea82491ae927564ea9060979f2a545e38ba9177a1a1466d8683179d31f65b78c910aaa290c63e8a1b15ed35d61d48d74a0832d748208c910aaa420c70e8bbd0d0a3ebc8318d74a10731645bd9083173a356a52cc16719793d1e64885551e8e2ef43428faf20c635d27a3cc59210641841d48d7493532dbc6488555135a26a47a38a58973738dc3a58b9b13892f3e7d78bcf15b22a948258bcb1c712e9679a8121174a41440024c2f8f5630ba5b9cc910aaa2dcc5008b8916e5280667a8c9f0afe2a544a18c8d1786391c6438adf195232442aa8cf518f628046018b5b147a28ec5128a3d147640bc342833b1c620efc23c8d371966043465e4a25935a272c5128cb318ba0adc342833b197a38c463c8f7d077e279c4c78a7f045d2e264fd8c03147a28ec5c48f750d0a38c41df8f7519b61a0c19d8c790d0a15fc5e38a951286424471b8f5705fe29fc02b8b5f1a6e38e46598bcb171e2d646f44f57a1222a2c7ab8ac9138b271471c4b899922155467a8c9e9f370704795506b978e201c83549cb944e272c5904b73928626b41a28b9716e6381a617c1c1147d40665e48605100e40625e1cbc3190e30bc7cd843f19793e6e5e18c8716de32442aa8cf518f630bc7cd8b8904be3b9a5c4c9b717123b0c65e4ee7941229b44d48ee720562da477c8b9712da296a5e1cc2f1786302c6af89f90c5a40046998f2697872a5c5e18c2f1f362dbc5b38c03162627fc50085f5087e32cc12f89b71b56002433a8973191e34ec65e8fb91a7a2fec296845b1aa63aac22b8d049b573b345ee8be514222a8c5488b890f7637bc1958daa942326b45084d9997f614b46cc8b511aa52c4e7cd8c910aaa2f0c54b8fdd18fa290c5898c2f16de32442aa8f9b17862a5c7ee8c7d14862d9c6018fc513f627fc500843f163226dc4d18c5b1dae2a8c7ae8d5317a2337c5878af109aa265471c4c5b952e2f0c62d8c591a923b343268009134a3a42589ccb3135209245ee8d74932b))) (q (q (ReplayFast.packedGroup 5 0x27c46c68f90984f305455b8171173e309c3428cdb18be380c0048a2115b63b348258d3b197a2a445848c77170223e46a98cf518f62d444db889d1d56221c50c4cd797862e5440f8b9719ae250c63e4aed95da28325d7ca9b1786250c5d789ab19b6300c8364a61812629845e08a9b15422ea43128c291d7e21fc4bc8ac1036131de77b8c76952f29845508a970d0a336c62f8c371af600240088ecd1f462be4701888320b52d465a88fcb14062a8a639cbaf18e62a6c4a18a3d147632345368685067615fc29283bf18f23b644e58af3196629dc23f8e5894db32345365069a0d2092c55d800894db2f045364bc3992215545e18d1b16e637dc6058c9f197e33d463d89ad17063b544eb89e520c227445048ca11c423c3c4de89ff1dc926b66488bc31a362dcc64f8df718162e0c76a8943141226b44f28e2119423c3c7be89d7197e33544ff89bd1c1e306c65e49bd937a273c2818f0a993f2f0c7234df79bee327c6488bc31ab234d45b98d2b1da62f7465f8c690b322c92695cb6f1922155467a8c7b16e62f0c6ac8d351706346c63e89a91a56328478781611a3e34ac83b909520c1347e5518d1f172636ec50f4ed397063b926fbcb6f193e32442aa8cf518f62dcc5e18d591a6a2e0c4db8df71da633547c18be516322a646438bdf180632442aa8d9917be32442aa8a2715463b5c4cc8c591f5a35b45df8d5317f62f426ccccb31b3228446ec4c87990e2cbc65e4b1996e62dbc4db8b1918f937665518ed7133231646ec8bbf16a2354c5e8cbd11b421a0c00284d51d1a399458a4c9f99222dcc64f89e51786346c4a189ad1642292c1a28a091966388474d89d317063b0a4e9c9d3028e32442aa8cf518f62e0c5ee8ed31792250c4d6898319aa3e0c7ae8e0718063b3c6a98b5303922e9458e84791975274e6438cbc964332344d683451422381c5a98b20937b26f44e98e231732389a7becb8313ca3df477f80bf087e349264fcbc31c8d2dce5b78bc316e6327c70e89d51922356469a8f091922356469a8c0b178e34745e24f09990e3c2465e49d599222f0c64f8d591a6a38745b98c0b18fa26a4648855519ea31ec69589d51dba3b6c6598b7716f62f9462c8a95049640ec3428b3f0675347619d8c791a3a1a146488555153a2f7476e8edb16f62f9462c824b16292f16648855519ea31ec5e28d3f18162e146fb8edc9a7f26dc69f824b18b22dec6058cb913ae3b7465e8d3b20c2089467d8eaa967f347463c8b15962a2cfc7174c9f96e6327c5e18f271c8e321c6288adf128626b45ad8a3d1476302c54a857f205e1a1419d8e3118f20efc503857f152a321c23f8a7f1979) (ReplayFast.packedGroup 3 0x2f044d48c3f0c4a298467b8a97181630545e18fe7196618942368bc115362e5440f8f65101a41245f4873100a23fec63b8a3f15ce097c82b89b717f62e346e24c15982a3ef455b887f173e407c3428bff1c5e424c5064a97996618942368c3f17822a6c5d48bc304be2a5c0c089b7173e3b147a88b8d00fe305460188051b8926a65e08a9b15422ea45e18fe7196630244d48c0b19ae3ef47d78bc31fce32cc77e8cdb18e53ebe60a8b9f0d0a3ebc57649a993522f0454d8aa117522f0c7f38cb316de32442aa8baf20d23f7463e8f33184e2f0c5048b9516ba32442aa881f02ce2e5c6b48a2b19ea388c63d8f0f13da)) (q (ReplayFast.packedGroup 1 0x387415c8bc29c3b2f0c70e8b8718ee03c465e4b879c3a2f0c5c38bdd1db931de00e816d18ed387670e8e4717522f0c7f38cb3172a27ec6048aa11536) (ReplayFast.packedGroup 0 0xb871c3a2f0c5c5902a970f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5000000002000040080021000000000000460000020040401400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5000000002000040080021000000000000460000020040401400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b23 : plus l z d 23 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ _s 22 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b24 : plus l z d 24 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 24 = true ↔ _s 23 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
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
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
  have b50 : plus l z d 50 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ _s 49 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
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
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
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
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  exact peel_all [8,34,46,48,58,66,77,101,102,106,156,161,175,186,205,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b24,b29,b33,b38,b50,b51,b53,b78,b80,b87,b93,b102,b120,b121]) rfl
