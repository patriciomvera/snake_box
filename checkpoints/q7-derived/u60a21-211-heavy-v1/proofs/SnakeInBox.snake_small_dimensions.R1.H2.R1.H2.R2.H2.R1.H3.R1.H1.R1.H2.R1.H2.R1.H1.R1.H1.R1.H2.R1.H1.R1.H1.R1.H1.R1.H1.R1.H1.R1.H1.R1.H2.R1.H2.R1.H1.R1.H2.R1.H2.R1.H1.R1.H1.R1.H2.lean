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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 53025075)) (leaf 53332555767885)) (.fork (leaf 106115691372719) (leaf 70925010083873))) (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 56351433)) (.fork (leaf 55530505150469) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 732911281978543932467369508872)) (leaf 4596271)) (.fork (leaf 66527500738601) (leaf 50467438656))) (.fork (.fork (leaf 4391269) (leaf 68725987057741)) (.fork (leaf 54494462076) (leaf 4227369))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 18144022454287)) (leaf 985462536780692576485103419406)) (.fork (leaf 1049843277800734667185862017064) (leaf 62127843418185))) (.fork (.fork (leaf 4325695) (leaf 14844413698051)) (.fork (leaf 4309265) (leaf 35736342749209)))) (.fork (.fork (.fork (leaf 58384713) (leaf 53582199)) (.fork (leaf 18143888236565) (leaf 53614971))) (.fork (.fork (leaf 56548065) (leaf 127005875364007)) (.fork (leaf 55253571) (leaf 70927023808609))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 58039191)) (leaf 629)) (.fork (leaf 55528894341157) (leaf 4243757))) (.fork (.fork (leaf 4374829) (leaf 38655893521)) (.fork (leaf 4424149) (leaf 55531042054213)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 112705378295877)) (leaf 671)) (.fork (leaf 4325697) (leaf 96216999387271))) (.fork (.fork (leaf 4424109) (leaf 110512261177481)) (.fork (leaf 4587977) (leaf 67627817787491))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 633)) (leaf 579)) (.fork (leaf 4374789) (leaf 4440499))) (.fork (.fork (leaf 52228882915343) (leaf 69823216672799)) (.fork (leaf 1064700371365736244199323451438) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 72018749874179)) (.fork (leaf 473577759523) (leaf 53385567))) (.fork (.fork (leaf 4571573) (leaf 134702322065461)) (.fork (leaf 58006419) (leaf 34636696870927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [8] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 1208304440598833875863278780520)) (leaf 4276521)) (.fork (leaf 58203051) (leaf 463107498759))) (.fork (.fork (leaf 136903762026649) (leaf 15976151900248694787)) (.fork (leaf 70926889525345) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 871577492225609516479219892256)) (leaf 112707257376845)) (.fork (leaf 57613155) (leaf 112706183602245))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4358465)) (.fork (leaf 53778831) (leaf 43435608825863))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 54843921)) (leaf 85214231765019)) (.fork (leaf 50601672770) (leaf 4473271))) (.fork (.fork (leaf 43756789853) (leaf 112705109794829)) (.fork (leaf 940910596906454227163330347068) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 601) (leaf 463241732871)) (.fork (leaf 140204578824383) (leaf 54712833))) (.fork (.fork (leaf 136905775554777) (leaf 44025258081)) (.fork (leaf 4309253) (leaf 85221748859011))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4456841)) (leaf 4456879)) (.fork (leaf 34636696870935) (leaf 12645390409731))) (.fork (.fork (leaf 435992208065) (leaf 4309291)) (.fork (leaf 57449295) (leaf 4358523)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 841863304062557166928214392852)) (leaf 74225826193411)) (.fork (leaf 52212482138) (leaf 118210990497927))) (.fork (.fork (leaf 53565813) (leaf 138004481728683)) (.fork (leaf 48934106603603) (leaf 4260159))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 89619258433539)) (leaf 42336097181701)) (.fork (leaf 443643552467) (leaf 4243755))) (.fork (.fork (leaf 4374827) (leaf 693292364427729395758477246472)) (.fork (leaf 54303183) (leaf 140202833862863)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 35736342700049)) (.fork (leaf 55073325) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 21441483431939) (leaf 1193447346517305449837751713954)) (.fork (leaf 43432789811215) (leaf 72018481422339))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 53332287234073)) (leaf 45631544647683)) (.fork (leaf 444985893593) (leaf 97318524526737))) (.fork (.fork (leaf 53598585) (leaf 96218610196615)) (.fork (leaf 138003407855771) (leaf 30239321546759)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 53332287348761)) (leaf 599)) (.fork (leaf 31339638497305) (leaf 4407687))) (.fork (.fork (leaf 134702591025205) (leaf 4391243)) (.fork (leaf 70925010313305) (leaf 4440571))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 29139004465157)) (leaf 62128917192777)) (.fork (leaf 95115071037453) (leaf 141304358985967))) (.fork (.fork (leaf 476933612333) (leaf 139103053717709)) (.fork (leaf 54532587) (leaf 4243717)))) (.fork (.fork (.fork (leaf 4391291) (leaf 136903762026697)) (.fork (leaf 62127843385361) (leaf 56695539))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 136904835899593)) (.fork (leaf 52822711) (leaf 4538775))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 66528037642313)) (leaf 67627683438675)) (.fork (leaf 57662313) (leaf 84122371432583))) (.fork (.fork (leaf 55450203) (leaf 57731139264581)) (.fork (leaf 35737953558581) (leaf 58384753)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 55531042086981)) (leaf 53331750412365)) (.fork (leaf 58384693) (leaf 475188568873))) (.fork (.fork (leaf 55614063) (leaf 136903762043081)) (.fork (leaf 129208120270947) (leaf 16084304263614980227))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 57432909)) (leaf 131407143362735)) (.fork (leaf 68727060930605) (leaf 17044242358287))) (.fork (.fork (leaf 55530505183301) (leaf 124805778268291)) (.fork (leaf 68726792233005) (leaf 53286355050)))) (.fork (.fork (.fork (leaf 54139323) (leaf 55433817)) (.fork (leaf 88521223397517) (leaf 136904298930391))) (.fork (.fork (leaf 53205321) (leaf 47830433718279)) (.fork (leaf 69827243532351) (leaf 137996964618331))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 443777786579)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4522423) (leaf 4505999))) (.fork (.fork (leaf 54696447) (leaf 85221614641283)) (.fork (leaf 665) (leaf 88521223397525)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 473711993635)) (leaf 85218258313243)) (.fork (leaf 120406926319643) (leaf 85218258280459))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 70927023825007)) (.fork (leaf 4407731) (leaf 92919001325703))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 58384705)) (leaf 653)) (.fork (leaf 53008689) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 123708011454609) (leaf 62129722466349)) (.fork (leaf 615) (leaf 140204444672215)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4522465)) (.fork (leaf 655) (leaf 4391293))) (.fork (.fork (leaf 4243837) (leaf 442032743119)) (.fork (leaf 69823350956063) (leaf 577))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(endC h 31 true (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 123705863938201)) (leaf 138004616012003)) (.fork (leaf 127008828317795) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 4325659) (leaf 18144022437911)) (.fork (leaf 80823433846787) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 125909316427875) (leaf 455590388467)) (.fork (leaf 68727597867061) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 107211712913411) (leaf 133)) (.fork (leaf 95111849811981) (leaf 127005338443943))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4260113)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4235779) (leaf 226))) (.fork (.fork (leaf 122) (leaf 43085619283)) (.fork (leaf 58186665) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 1064700371882249584611865968782)) (.fork (leaf 58384761) (leaf 48934106603545))) (.fork (.fork (leaf 4227457) (leaf 4522489)) (.fork (leaf 114912455172233) (leaf 4440501))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 112707257475149)) (leaf 955748349207967563039883952259)) (.fork (leaf 70927023349823) (leaf 4391245))) (.fork (.fork (leaf 42817151055) (leaf 54335955)) (.fork (leaf 101716973494325) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 127005338427527)) (leaf 4571537)) (.fork (leaf 1005271995260933923337441165334) (leaf 452637237995))) (.fork (.fork (leaf 4506083) (leaf 4440451)) (.fork (leaf 457066963705) (leaf 58384671))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 120406926254107)) (leaf 114912858317001)) (.fork (leaf 44) (leaf 125906229502117))) (.fork (.fork (leaf 62127843418129) (leaf 69825498701855)) (.fork (leaf 792339658304644129070137081888) (leaf 112705378295821)))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 106114751766697)) (.fork (leaf 4538777) (leaf 68725987057749))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 70926889590897)) (.fork (leaf 139103322218701) (leaf 15971647750865510403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(endC h 14 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4555261)) (leaf 436126442177)) (.fork (leaf 827006209980988204657079271438) (leaf 4555189))) (.fork (.fork (leaf 4325757) (leaf 4538755)) (.fork (leaf 455456154355) (leaf 4473337)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 4489665)) (leaf 54122937)) (.fork (leaf 123709085556881) (leaf 70926621139033))) (.fork (.fork (leaf 69827243728991) (leaf 66528306044981)) (.fork (leaf 464718308107) (leaf 469148033815))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 437468783299)) (leaf 4596271)) (.fork (leaf 141304358969569) (leaf 99513654517813))) (.fork (.fork (leaf 17044108140551) (leaf 4210983)) (.fork (leaf 141304358772929) (leaf 127007486189767)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4309293)) (.fork (leaf 101716972740661) (leaf 53332555735117))) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 121506840682651)) (.fork (leaf 4440573) (leaf 55040553))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4366867)) (leaf 58384685)) (.fork (leaf 4276505) (leaf 734096635537178628))) (.fork (.fork (leaf 4227393) (leaf 55827081)) (.fork (leaf 101716973658265) (leaf 708149458509379421723259224078)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 33538661785629)) (leaf 53332287332425)) (.fork (leaf 136904298930329) (leaf 48933972287513))) (.fork (.fork (leaf 70926889525313) (leaf 58384695)) (.fork (leaf 123705863938193) (leaf 42334217674757))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 137997098901595)) (leaf 4210959)) (.fork (leaf 14844279480323) (leaf 29140078338053))) (.fork (.fork (leaf 53926305) (leaf 141304358969537)) (.fork (leaf 24740152582149) (leaf 443375084243)))) (.fork (.fork (.fork (leaf 52828443) (leaf 46440415236)) (.fork (leaf 16079734143533146123) (leaf 137997233135739))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4538847)) (.fork (leaf 56171187) (leaf 123708011454617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4440525)) (leaf 123709622509769)) (.fork (leaf 99515801968661) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 57285435) (leaf 172)) (.fork (leaf 4243763) (leaf 50064736314)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4473257)) (leaf 4473301)) (.fork (leaf 631) (leaf 53689057392))) (.fork (.fork (leaf 57465681) (leaf 4227345)) (.fork (leaf 58384717) (leaf 445120127705))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 87421711769627)) (leaf 55056939)) (.fork (leaf 124805644050563) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1005262323854377006304043515926)) (.fork (leaf 53331750395977) (leaf 438945358537)))) (.fork (.fork (.fork (leaf 4506029) (leaf 57269049)) (.fork (leaf 4497955) (leaf 127004935774343))) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 451160662759)) (.fork (leaf 639) (leaf 117110136348821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 86322064891931)) (leaf 46843117578)) (.fork (leaf 44535388905489) (leaf 89619526868995))) (.fork (.fork (leaf 470893077275) (leaf 70927023808625)) (.fork (leaf 48934106505241) (leaf 57809787)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 70926889590881)) (leaf 18144022437905)) (.fork (leaf 439213826761) (leaf 53328528793617))) (.fork (.fork (leaf 112706183635021) (leaf 46732801155093)) (.fork (leaf 1183547452611514839355532492894) (leaf 4292989))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 47380054034)) (leaf 4399639)) (.fork (leaf 70926889607261) (leaf 54628696190))) (.fork (.fork (leaf 128108608430249) (leaf 53002939)) (.fork (leaf 138004481663099) (leaf 1163730740281207899548793618518)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 1129071441495734758279361364040)) (.fork (leaf 58399683) (leaf 4292929))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 106115288703145)) (.fork (leaf 911196408632676376074215096368) (leaf 4571575))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 643)) (leaf 469282267927)) (.fork (leaf 99509896388629) (leaf 4334095))) (.fork (.fork (leaf 42145980485) (leaf 127008828055651)) (.fork (leaf 437603017411) (leaf 139105067032699)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4456849)) (leaf 4456865)) (.fork (leaf 4588027) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 31339772813353) (leaf 18143888236557)) (.fork (leaf 4210987) (leaf 673482905652448238364382052364))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4276569)) (leaf 30238650343447)) (.fork (leaf 4325729) (leaf 47782756376))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4522493)) (.fork (leaf 139100905971885) (leaf 55630449)))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 110510650499207)) (.fork (leaf 4424129) (leaf 138004750229731))) (.fork (.fork (leaf 4358513) (leaf 4243813)) (.fork (leaf 62129454227497) (leaf 1049843277800703140339202981928))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 140204310323383)) (leaf 51944013910)) (.fork (leaf 4571529) (leaf 4260217))) (.fork (.fork (leaf 58384681) (leaf 472369652513)) (.fork (leaf 473846227747) (leaf 47830836387863)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 585)) (leaf 136901614280857)) (.fork (leaf 29138736029701) (leaf 460154348287))) (.fork (.fork (leaf 35738356211743) (leaf 100615582834823)) (.fork (leaf 99509627953173) (leaf 53328528744465))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 70927023824991)) (leaf 53942691)) (.fork (leaf 112707257344069) (leaf 123708011454621))) (.fork (.fork (leaf 99513654485029) (leaf 4342113)) (.fork (leaf 434515632827) (leaf 76424849481731)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 732911280207620468745741565960)) (.fork (leaf 53959077) (leaf 42280214599))) (.fork (.fork (leaf 453979579121) (leaf 134702322573365)) (.fork (leaf 443509318355) (leaf 141303956119769))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 53332555702301)) (leaf 673482905652376172523805573128)) (.fork (leaf 137997233119323) (leaf 5014111))) (.fork (.fork (leaf 56367819) (leaf 117110136316053)) (.fork (leaf 86322065793051) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 31339772813337)) (.fork (leaf 4227417) (leaf 66524816023605))) (.fork (.fork (leaf 130307497500845) (leaf 54483429)) (.fork (leaf 124808194449539) (leaf 105015105904783))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4407695)) (leaf 139105067163771)) (.fork (leaf 693292364427837485998026178580) (leaf 70926889607277))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 53746059)) (.fork (leaf 141304358985975) (leaf 107212249784323)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 141304224751809)) (.fork (leaf 4555177) (leaf 16084238292916330507))) (.fork (.fork (leaf 461496689413) (leaf 58384765)) (.fork (leaf 4530727) (leaf 121510330736797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4260209)) (leaf 136904298930377)) (.fork (leaf 124802288099427) (leaf 64328208916533))) (.fork (.fork (leaf 455724622579) (leaf 673482905652448238364382052360)) (.fork (leaf 4473315) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 931005867666333557036501762104)) (leaf 4555235)) (.fork (leaf 53823291506) (leaf 116008879808643))) (.fork (.fork (leaf 49796268086) (leaf 136903761928345)) (.fork (leaf 4407703) (leaf 123709085556937))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4506057)) (leaf 445254361817)) (.fork (leaf 58384725) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 54352341) (leaf 4424117)) (.fork (leaf 80814775779332) (leaf 911196409186092210183895384112)))) (.fork (.fork (.fork (leaf 154) (leaf 470758843163)) (.fork (leaf 4260169) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 4374801) (leaf 478410187567)) (.fork (leaf 53332690001951) (leaf 1124114240803434059977488121926))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4268551)) (leaf 110512261111943)) (.fork (leaf 4587981) (leaf 55417431))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 99513654550581)) (.fork (leaf 69827243729007) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 56924943)) (leaf 69823350956087)) (.fork (leaf 4358441) (leaf 54155709))) (.fork (.fork (leaf 4440533) (leaf 53401953)) (.fork (leaf 4391279) (leaf 105014032031887))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 110512261243017)) (leaf 99513654485013)) (.fork (leaf 66526426865689) (leaf 38521659407))) (.fork (.fork (leaf 140203773452463) (leaf 96217938927759)) (.fork (leaf 66526426767385) (leaf 4522453)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 4407803)) (.fork (leaf 583) (leaf 67627683438643))) (.fork (.fork (leaf 623) (leaf 91818415939715)) (.fork (leaf 4555181) (leaf 56875785))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 106115557138605)) (leaf 114912724066449)) (.fork (leaf 141304358985951) (leaf 4342033))) (.fork (.fork (leaf 107213323526147) (leaf 136904835915977)) (.fork (leaf 85214231748619) (leaf 78624276406403)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 657)) (leaf 4227333)) (.fork (leaf 99509359501333) (leaf 4342021))) (.fork (.fork (leaf 66526426882073) (leaf 4374825)) (.fork (leaf 29140078370853) (leaf 454113813233))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 737863646672391243276268879882)) (leaf 55958169)) (.fork (leaf 99516339658901) (leaf 43354087511))) (.fork (.fork (leaf 94018647187587) (leaf 66526963769417)) (.fork (leaf 55401045) (leaf 56154801)))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 125909315919971)) (.fork (leaf 70927023611969) (leaf 4309289))) (.fork (.fork (leaf 58384665) (leaf 35738221977645)) (.fork (leaf 70926620958785) (leaf 827006209981051255601953849414))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 53762445)) (leaf 141304224555201)) (.fork (leaf 464852542219) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 53330676293657) (leaf 1247920940039705221737177612408)) (.fork (leaf 106114751783085) (leaf 124807791796355)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4555257)) (leaf 4440493)) (.fork (leaf 95117218521101) (leaf 66527500738633))) (.fork (.fork (leaf 88521357598865) (leaf 56498907)) (.fork (leaf 1247920940039705215139034103928) (leaf 123709622460577))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 1129071441495734758279226654792)) (leaf 129207851311203)) (.fork (leaf 136905775308983) (leaf 4211027))) (.fork (.fork (leaf 4424185) (leaf 57731139051561)) (.fork (leaf 4407759) (leaf 970595771292620742025836265480)))) (.fork (.fork (.fork (leaf 4522401) (leaf 4391281)) (.fork (leaf 935920755438411884356153589818) (leaf 4456951))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4424081)) (.fork (leaf 1084509830362490931464203714614) (leaf 68727732084829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4473303)) (leaf 4407743)) (.fork (leaf 70926621024345) (leaf 136904298930389))) (.fork (.fork (leaf 106113677910161) (leaf 476799378221)) (.fork (leaf 70926084153425) (leaf 1030033819615609698665949691936)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 1262776220732490710621275799678)) (leaf 123709890928845)) (.fork (leaf 128106594902153) (leaf 432904823479))) (.fork (.fork (leaf 40132468775) (leaf 56711925)) (.fork (leaf 645) (leaf 4358445))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4571583)) (leaf 58383297)) (.fork (leaf 4522451) (leaf 4260121))) (.fork (.fork (leaf 70927023808577) (leaf 4473223)) (.fork (leaf 72019286728707) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 89620063739907)) (.fork (leaf 100617059360903) (leaf 4456895))) (.fork (.fork (leaf 54663675) (leaf 55990941)) (.fork (leaf 35736342749201) (leaf 457335431929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4555239)) (leaf 822024830477183337389646970892)) (.fork (leaf 575) (leaf 53188935))) (.fork (.fork (leaf 42334217805837) (leaf 48185458718)) (.fork (leaf 123710025162959) (leaf 26)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4407779)) (leaf 140204444672231)) (.fork (leaf 130303739076653) (leaf 4465183))) (.fork (.fork (leaf 17043571204103) (leaf 80823165411331)) (.fork (leaf 54876693) (leaf 461630923525))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 4571567)) (leaf 56892171)) (.fork (leaf 56187573) (leaf 112705109844037))) (.fork (.fork (leaf 129207851573347) (leaf 475322802985)) (.fork (leaf 4424169) (leaf 118209782145159)))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 41877512257)) (.fork (leaf 56908557) (leaf 4374811))) (.fork (.fork (leaf 53330676293661) (leaf 4456897)) (.fork (leaf 693292364427837485998026178568) (leaf 1247920940039705221737177874552))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 4260135)) (leaf 4358525)) (.fork (leaf 647) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 4260137) (leaf 136905641074869)) (.fork (leaf 141302345244833) (leaf 466060649233)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 103916265447477)) (leaf 56138415)) (.fork (leaf 464449839883) (leaf 62129722662957))) (.fork (.fork (leaf 44964896879) (leaf 128108608643239)) (.fork (leaf 68725718556749) (leaf 53221707))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 1158785629363652716749034913876)) (leaf 111610833232003)) (.fork (leaf 53330676293663) (leaf 139104933028021))) (.fork (.fork (leaf 38790127635) (leaf 460288582399)) (.fork (leaf 139103053652125) (leaf 57990033)))) (.fork (.fork (.fork (leaf 4276485) (leaf 54680061)) (.fork (leaf 112711552868493) (leaf 135805324288227))) (.fork (.fork (leaf 51407077454) (leaf 57826173)) (.fork (leaf 87420906365063) (leaf 99509359386645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 8 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 57629541)) (leaf 461765157637)) (.fork (leaf 4292907) (leaf 56335047))) (.fork (.fork (leaf 16079800114231795843) (leaf 125907840344261)) (.fork (leaf 1129071441495703231432567619656) (leaf 40266702889)))) (.fork (.fork (.fork (leaf 54860307) (leaf 1084509830362490931463398277174)) (.fork (leaf 4506031) (leaf 42951385169))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 131405532487823)) (.fork (leaf 4440531) (leaf 58219437))))) (.fork (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 1105924)) (leaf 250)) (.fork (leaf 4489725) (leaf 140204578791547))) (.fork (.fork (leaf 4571561) (leaf 66524279119913)) (.fork (leaf 4301323) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 851768033450220264447797690392)) (.fork (leaf 130) (leaf 70927023743041))) (.fork (.fork (leaf 4210971) (leaf 4456873)) (.fork (leaf 439079592649) (leaf 5021876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(monoC true 27 8 (by decide))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 1064700371882249584611597336622)) (leaf 906244044492244896076461097006)) (.fork (leaf 113811198697607) (leaf 470624609051))) (.fork (.fork (leaf 35737953542185) (leaf 62128917192781)) (.fork (leaf 593) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 7129)) (leaf 452368769771)) (.fork (leaf 641) (leaf 134702322327605))) (.fork (.fork (leaf 4538769) (leaf 4473289)) (.fork (leaf 668530540958600925356459376646) (leaf 72019286745091))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 464584073995)) (leaf 931005867666333555936184696888)) (.fork (leaf 140204578660475) (leaf 476665144109))) (.fork (.fork (leaf 100616656707719) (leaf 5021748)) (.fork (leaf 4424161) (leaf 57072417)))) (.fork (.fork (.fork (leaf 4407763) (leaf 67626341195803)) (.fork (leaf 931005867408065628105368862776) (leaf 4407683))) (.fork (.fork (leaf 7194383321030331514884) (leaf 4407751)) (.fork (leaf 965653078595662189055595044870) (leaf 136904835915945))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(limitC h true)⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 693292363247137775041065943048)) (leaf 53330676293649)) (.fork (leaf 106113677861009) (leaf 41743278143))) (.fork (.fork (leaf 51809779796) (leaf 52228882915351)) (.fork (leaf 635) (leaf 1049828770395719859609753681960)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 4276581)) (leaf 727958917284696619459446849542)) (.fork (leaf 137997098901619) (leaf 136905775440055))) (.fork (.fork (leaf 53017886822) (leaf 757673105447744466510940487698)) (.fork (leaf 46732801122309) (leaf 4292891))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 66528305913909)) (leaf 52231030431771)) (.fork (leaf 4407767) (leaf 4505987))) (.fork (.fork (leaf 48453926946) (leaf 62128917192783)) (.fork (leaf 4538839) (leaf 66528037642341)))) (.fork (.fork (.fork (leaf 4227425) (leaf 4268551)) (.fork (leaf 83022322917507) (leaf 4489647))) (.fork (.fork (leaf 92918464454791) (leaf 466194883345)) (.fork (leaf 4587989) (leaf 4358443))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 46173003905)) (leaf 4522491)) (.fork (leaf 457201197817) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 4563499) (leaf 43488321625)) (.fork (leaf 871577492225609516479488393248) (leaf 140203773255855)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 53975463)) (leaf 70926889394241)) (.fork (leaf 4432411) (leaf 70926084087873))) (.fork (.fork (leaf 136901614280873) (leaf 1158778375661147563935220793428)) (.fork (leaf 57645927) (leaf 625))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 836910939368709853920291733522)) (leaf 101717107974313)) (.fork (leaf 1079557465668652625655670014100) (leaf 66528440148023))) (.fork (.fork (leaf 139104664330421) (leaf 698225385127853240133640929290)) (.fork (leaf 4522421) (leaf 62127843434573)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 792339655980340863884071403552)) (.fork (leaf 136901614297269) (leaf 72019286777859))) (.fork (.fork (leaf 4292909) (leaf 112711552966797)) (.fork (leaf 45501833335) (leaf 4571571))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 69827109511223)) (leaf 4342043)) (.fork (leaf 64328477483107) (leaf 120406925860891))) (.fork (.fork (leaf 4407727) (leaf 742796666782183246296282071052)) (.fork (leaf 123709622493385) (leaf 4588003)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 58384767)) (leaf 69827243728959)) (.fork (leaf 437334549187) (leaf 455858856691))) (.fork (.fork (leaf 67626206978075) (leaf 140200551833775)) (.fork (leaf 98) (leaf 53331750395921))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 56515293)) (leaf 4456953)) (.fork (leaf 58022805) (leaf 58384719))) (.fork (.fork (leaf 58384741) (leaf 55777923)) (.fork (leaf 99517413531813) (leaf 123705863954585)))) (.fork (.fork (.fork (leaf 4538837) (leaf 39033669476355)) (.fork (leaf 4424105) (leaf 478275953455))) (.fork (.fork (leaf 141304224751841) (leaf 139105066262651)) (.fork (leaf 35737953542169) (leaf 23641312026627))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(endC h 38 true (by decide))⟩⟩,⟨⟨(endC h 49 true (by decide)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 812149115899509319876720754696)) (leaf 4260161)) (.fork (leaf 100617059377319) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 67626072629275) (leaf 4325657)) (.fork (leaf 4432411) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 136904835899561)) (leaf 911196409186092209084383756336)) (.fork (leaf 88521223381137) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 57056031) (leaf 47245819920)) (.fork (leaf 4505993) (leaf 114912724066501))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 4374849)) (leaf 70927023743073)) (.fork (leaf 117111747322053) (leaf 55810695))) (.fork (.fork (leaf 70925010280529) (leaf 4227441)) (.fork (leaf 4227373) (leaf 70926621089889)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 139104127393965)) (.fork (leaf 53332287348809) (leaf 88520417992841))) (.fork (.fork (leaf 4276601) (leaf 871577492225609515379708264480)) (.fork (leaf 57088803) (leaf 649))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 66524279119897)) (leaf 39035280089091)) (.fork (leaf 4530727) (leaf 57252663))) (.fork (.fork (leaf 110511187370119) (leaf 55024167)) (.fork (leaf 68727329169461) (leaf 119311441764563)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 140204577906811)) (leaf 473980461859)) (.fork (leaf 70927023825015) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 140202833862871) (leaf 4276553)) (.fork (leaf 137997233119347) (leaf 2163392811492445440261135065858036871672676356))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 99517815234611)) (leaf 1109271653573455062324326301760)) (.fork (leaf 45636067449) (leaf 54893079))) (.fork (.fork (leaf 450892194535) (leaf 4235779)) (.fork (leaf 5014110) (leaf 66524279136309)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 435857973953)) (.fork (leaf 48856629288) (leaf 4522393))) (.fork (.fork (leaf 469013799703) (leaf 55530236715013)) (.fork (leaf 4407783) (leaf 58384737))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 124806046703747)) (leaf 454248047345)) (.fork (leaf 53795217) (leaf 58384657))) (.fork (.fork (leaf 4489723) (leaf 68725718491165)) (.fork (leaf 1059748007188411278803332268172) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 109410601984131)) (leaf 871577492225609516479488393296)) (.fork (leaf 4522431) (leaf 679))) (.fork (.fork (leaf 44535523156041) (leaf 42414448713)) (.fork (leaf 52229017165851) (leaf 130306155323469))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 135805726941411)) (leaf 134705544077493)) (.fork (leaf 57105189) (leaf 472235418401))) (.fork (.fork (leaf 4571523) (leaf 681)) (.fork (leaf 4309361) (leaf 4489645)))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4301323)) (.fork (leaf 4211023) (leaf 92919001391241))) (.fork (.fork (leaf 42334217707533) (leaf 39192829977)) (.fork (leaf 1143928535060736335292688089166) (leaf 4563499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 99509896421429)) (leaf 140200686117039)) (.fork (leaf 1247920940039705221736103870584) (leaf 54319569))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 452771472107)) (.fork (leaf 56531679) (leaf 52642485)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 970605442699177659059233914888)) (.fork (leaf 76425118900227) (leaf 140202699579599))) (.fork (.fork (leaf 120407060602907) (leaf 62128917192721)) (.fork (leaf 98416693764227) (leaf 53332287348821))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 54499815)) (leaf 4325755)) (.fork (leaf 127007083520135) (leaf 124808731320451))) (.fork (.fork (leaf 4571585) (leaf 106113677893785)) (.fork (leaf 62129453998121) (leaf 46574649350)))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 119311441764553)) (.fork (leaf 140204713140347) (leaf 55974555))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 437737251523)) (.fork (leaf 123705863954577) (leaf 4505991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16e43b94a9f8b7212fa54ec5b9080a0bea54dc603142d2a661978a16952f00f450b4a9590ce285a549c5a5142d2a4615c8a16951f285c01782449233246450b4a8d942e174c1224a8b905e285a544c57b142d2a1e1448a16950b1af450b4a8387ee285a540c107142d29fe3b78a1694fb12f450b4a7b835a285a53cc329142d29de50a85e1142d29d650a82e5142d29ce3888a1694e3285c2318a1494df285c0ae8a1494db285c3ed8a1494d7285c2918a1494d3285c1168a1494cf285c3328a1494cb28541ce8a1694c7285c0558a1494c3285c41f8a1494bf285c1498a1494bb285c4378a1494b7285c110824494b3285c32a8244921b243450b4a57942e08d450a4a55874e285a529c849142d29462c68a16949f0a7450b4a4d8b720642525c57708a6126c31d81fd0ea6049c37f877b070a017a524ca1b0211291e35b8250941328245028887006612bc13b8283042205242e18a0e9487288c22e8707106613044328a12948b275c3b4858b08d628dc2618397148a28144438a0913a608440a48a330b860ac450783a505060bac25783cf045204345214a4584ee0c744908282948710b40d34a378e8e274c51b4a418436194c4e289c90e9928fe0c789d5147b07bc0d34a3b93aa28e63a38a378f4a069a519ca05110e250449e82110292170c5064a3591d628d44748997133628cc2954a3593322132519ca2d0bb207a441984c110c928c64748391006228a2517c4f509860e5c490831d050528b64008a2d117222ec3bf840d00ca0f22516ca030e7e035434580650efe22fc2064a2b944628ac22e883309821c1c509886503d201944cd840c9457288c38388e71453265c2954a238afa06c4513c6e103d220045128a27117622fc5114a27944e096431586e1056e07a4426806512d21032513c0d507921cfc50188b90efe25844b1840d109a153415b862a944b22f44608a2390f6280c3bf8a218d161cfa50fc277063a0e5a50ec1c90d01286e1c882dd01d218fc43f84db01761f94067873494330d742064a158ff6285250bc547142b18f41b74a13942623944cc884c9427265c2954a11870224e43264a0f927624fc506c38113da1932505c28312761da44f7838094132084503c7bb140b221c1664a038b721352500c2d108f527fe109847a93fb192423d49fb86fa11ea4fcc1d508f527de23d834d02f127d623d824702f127ce23d867b02f127c623d872d02f127be23d847d02f127b623d82ff02f127ae267853493d306f429a49e78cf216c423d49e58cf21bb423d49e38cf210e423d49e190be19e24efc59b0cf1277636d867893b717c433c49d98cf211cc1db49d78cf205ac1db49d58cf214b41db49d38cf208e41db49d18cf20ea41db49cf8cf202e41db49cd88f60c2406149cb88f6006406149c98cf219fc17d49c78cf20ef417d49c58cf2032c17d49c38cf21ccc17d49c1902614d24dfc7790a6926f626285349377182429a49b9866614d24dbc0410a6926d618f8534936714d4155824493630bec0468678935f0bec40f8678935b0bec2b4867893570bec13a867893531e8c06149a78bca030a4d2c2e90185268e38c80c29343030c422872a933f030c14c872a933b030c0df872a9337030c19e872a9333030c024872a932f030c43a872a932b030c34182fa9327030c1df82fa9323030c06682fa931f030c39c82fa931b175c29a498b85b614d24c4c7050a69261e17d845b0185261617d81530185260e17d87d10185260617d8519018525fe39e82fa92fb006c17d497b913e0bea4bcc5e305f525de17382fa92eb1c4c17d497385f6044c000497185f61df4000496f85f6132c000496d85f606e4000496b85f61834000496985f60ce4000496785f6010c000496585f621c4000496385f616ac000496185f60afc000495f87d205e24aec0f902f1256e25b817892b306940bc4957864605e24aac85d02f1254e2cc817892a30abc0bc494f8fe605e24a6c24d02f1252e33e8178929305e4457847a928f05e42fb847a928b0bcc0bc494382f21fa423d494182f208f423d493f82f20ebc23d493d82f2215423d493b82f20a9c23d493982f21b5423d493782f21b8c1db493582f210a41db493382f21e841db493186d20912497c077048924b62ac8244925709a412249298d360912493c529076d249611b83b692470edc269867892430edc1018678923f05e4087872a923b05e4263872a923705e40db872a923322541224917848a017429a49158a6e0912489c245049214d2488c245077214d2487c245017a14d2486c3930489242e233872a9213058439549078fc21caa482c5270e55240e118872a920319a439548ff873e1caa47ec0af0e5523ee420872a91f316b439548f785821caa47ac72b0c6e030a479c72b00ea030a478c72b101a030a477c5570e5523b63958699018523ae39580e3018523a639584990185239e39583130185239639580230185238e39584510185238639584090001237e12282b30a692376095824491b71e5412248d983be091246bc3550489235600087f70e55234e00085410e55234600082550e55233e2178000919b13dc00048cb83e20002464c6310001231e000875d05f5231600084b105f5230e00086d705f52306000878705f522fe00084e105f522f6000834b05f522ee000805b05f522e600087f105f5) (q (ReplayFast.packedGroup 6 0x2efe3648bbf0fc52e8e5d18b7697fb2a644584a3d947a063a5fcc44b17f12fee1f0837917f3142c37b8a1097ef275c3b489d3031e24841418899034e20ec5fac60703dd2fce31d80e497e309e4004894497df1d1c2354aa5959a2a925ebcbd1072e0cc4261883b0ed22f5c1414bed93aa0f3c50581a697d72bd44584be9913215ac04a4be79132029a5f2c46502fd2f8e20f868097c328dc2354bdf960a190a5eec5010d3a076a5cfcb9f0ed12f6e39a868508e92dc604a8381140a15aa5dec27f00892efe4ec8a3f0ed22efc49c893b17a22ef41cb82b109862dc25ecca3b08d52efe36487e3147e112c4908bbf162a0ac45b8ca3b16e12ef64fa89f70c9a0a0c3b486f70c0e0de45de4bd7913227cc5eac3e10c9a2f4e37b837897a3112c1088277063a0a0a5e7cb1509ea0f3c175858b074a11ac1588747177e18ba49acaf512692dae2438b6a96d305bc5b44b9397260072504ca090a39290e1048a42972b2e541194a0b941610b25e6c2830d6a0c7432f4a0d889628325dccbb90eb52dfe41d889905052d160d484e907820bc433786d10692110c5a28b7f04e2188c26084b904a22cec5118b20979709445e4c4b90c452f1e56489eb159e1d84552827b178b0bd425a4bc387fa000a4aacaff0b9e25540cc4bc1863a2e7a5dfc9f113ee0e0414187690a16181c5dec3e1113220ea5ddc6ff07092ee632686f70c8d24d6499893500092ede08b82fc976b2bcc4e64b45968a290a5d9c2f50b0d2e8e49f89f113ea27dc1c0864d17461da2507c44b06f2142c37b8a0e97630f84506c3790a161bdc5064baf90d207bc0d34aed95da183a5d6c2f510152c5658a82829757197c35a4ba984e217625bbcb7705052d1e21d83d4970b172c5c24b4f94862d3c5138b470cd92e9e3da82ee974b08bc4214ba3961e130c285839707c2176a5d0c6070c5d2e7e1cb84c29687290c104887f09b62d0c05d4b4196821f925cecac90ec12d1e50c8b4705dd28665548a1896db282428e8b6c97370c3c1334b998232015c3da4b97908e21da5cac8a31727097c09a8a0b941628241144b9187f619b25c1c09b0dfe2e0c3a94b8f8b96193a5c6c39105ba09c45becb7d0a092e2e2e5833f171314041ea4b8794721c6c01a4b85842e017a503c31d140e02525c1c5010f560f5409385cb142e085c127805e942f216c50b8596970319bc3684b7f906611741ee87b516fb015c39a81190d0a11d41d54b7b8756046402b4b79861e04da5bbc9f113ee0e0450fc769140a287c2614b45968a08224e6c995139227340be4b758fca2dce31f80bb09b621fa5b8c46b108d282e0da810d14160e5a5b7c1a113692db619884c31416197a5b5c52f16d321440e585bd06e2290a5b3c87b0efd2d9658683dd0c7e21fc26d80bb0fca033c31181a9097213a41e0868505e211d433783ab0da204641a480570286141440c8271006217641c8883302121304509879b144a213443281e9167609425b1c7530dfd2d86232817a96bf2aa40ba4b5d8c4a045c07b4b5b84022d6639a81830d0a1c8a5a9cb5311721dfc1e48a2b07ba18fc43f84db01761f94067873496af251c1a8497988f225e41204b5591ae2b4c16488fb827e23ec0ff4b5394061cfc06a8a2b07ba18fc43f84db01761f94067873496a3288c4264b4f906611741ee8b4d8c7e1cd443f8b4b819e136c3f280ba969325842064b4784122d1643f84db01762d0e3f28b41819e1cd2593cb2711692a9657a824f0ef62a940914b3985fa2ce40b64a1995821c9a512c8c31432289259fca8d04b61a5c1a24a138b460cb426088330bb2284a59ec5090e4d2cee4b3896d14592ce63ef8186966f0bd445a4b358d5620d2599c30f06e52cc62328484965f16fc0ff4b2d8d56068a595c1a30d5611da594c587164f0bd40094b25916a2c8e17a88a4964325c44b6884d11862894206835d14261e6c2ec85a3163f20cc2604a2390ca07a2521c4a514861d540aa8a229487290c0b381e9163b25944b58a2c94171da44f789f314162c3c3268939127e2c6a505c5db07c208442858277063a282a58dc3810506281458cc27706392c5e587864c962b084413b831d072e0cc4261883b0ed222644f78b1387c2142c1c04b118352026c37f87530c7621dc423846b09ea28dc1e782eb074a0cfc28083d50b96193c0818250961f221c2e14a05940a0522503ca07011d2c363838a22944f1dd45134b0b8b721eba584c081102d2c1e2af826e960b1a7c1eb4b038942066a580c31900592bfe44985d095fb0b643814afb88b2054257cc7cf0a2d2bde10d865295eb0e2c0504af3905a15e2578c2870d752bbe1fa810495db0c9c01c4aeb90c2167a574c2b50db92b9e210812c95cb1e5c2754ae383c6189a570c35900c12b7e068873a95bb12240c54adb860e005256cc89d0bbd2b5e171870e95ab11840ad4ad38fb21482568c22b0cc5285622f8a14959f055c50a4acd8a362852565c65b14292b2650a836d0a692b1e50a807d0a6927064e08a14958b127450a4ac3832e2852560c31514292afe0148a14957b173450a4abb85ae285255cc70114292ade22b8a14956b095c50a4a17942a1a1c50b4ab3942a062450b4ab1942a0c1450b4aaf942a226c50b4aad942a177450b4aab942a191429a4aa9942a0ddc29a4aa78fea2852552c53d14292a8e1298a149543) (ReplayFast.packedGroup 6 0x12e4340809b0dfe1d4c31d88770d921f8c39a8a3f0d0a11d41d5811900ae28cc4b982510c4612e404d86ff0ea618ec43b89b918b61e4c340884708d628ec5b686b518aa06544b982510c4612e404d86ff0ea618ec43b884708d628ec5b686b518aa24ac5f682eb074a0cfc280869d136e26e442c89bb12de25ac4b28a2d15fe2f5c61e858f143a316c274897304a2188c25c809b0dfe1d4c31d88770e6a1a1423a83ab0232015c28286a30f261a0454689f5072228c416e8031056203a462287b505de2a0402983cb1451287662d84e90e6a1a1423a83ab0232015c3c98681151a17f4394811d143a07a44d889ad188e2c1c51a8a3b16da1ad45408c4c946b0bbc52187b510fe03a426d8a1301761e6c3918a25109a219426083fb18920d140298ae314ce29d45418a7916ae19b40c18afb052a03c41f9809d052e0d1c0b98c191602123c578808900aa1dc40ed4a338562250c5198a35050609dc074831d0f6a197c17786b5121a2a041f6888098ab28ec4a48c3697af316c27489f502121cd434284750756046402b85050d4628c4158810907220b740748c5b09d225cc12889b9136e1cd450d86850c461e4c23a84b90d020eac04d81190dfe015c3a987b505de2a044db811d0c7621dc423846b14762db462686b4988b316c4a48847143611ac3c98a3b0d022db435a8195186d287662d84e912ca25ac516896f137226dc4dd8b0904ca313c42c8c470b1e1cd461e8685021211d41c88a1b07560b743c9811901d21a0402b8a8d0a0a1ed435182ef00622a040298a1d11fa265c2954c4f92e609444b2896b145a25bc6218bbf189e27cc3b4892117a227d44a48c45147624845eb4c4588d60ac45df8c4510ee1b3431d837b0ea6104437f809b12e6094425c862312ca1cd46178b4316d61a04177835315022434611888118aa181a627c8770b1e18ec61e875302121bfc04d84b90c46286a621c921050625cc128896513e6315c621862307c212e444c809b10761bfc51f87530fc618ec5a5c6c910ed315632f83ed0d69311e62d84e9137226dc4fa811d10b21ca4623885912e609444dc89b718aa28ec5b681450d6931562358c5512e609442c5833f0a020f542e5864f020613a44fa896b12de2d2c4268965145a07a443284c110b204744dc89b70e6a313c34284750756046402b8c4b0f6a0bbc48682811101312e0748c4a98ab025462a88770c761d4c37f809b0972188c5ba4c478e6a1a1423a83ab0232015c6238965146a315c0748ba713e625cc12886230972026c37f87530c7621dc36487e3147e20ec5f48a8118b12fa634087931472250c5198c5905062a245f44c4785623114235892113e628ec5b68a1f0ed21ad4261892b188d31164b98251188a2dd262dc97304a228e4081893d1286193c50f85cb147630ea623cc47072d316662c846b14762db462686b498b3243462a8095050222025bac96512d628b40f4896f12e609445a5884d10ca13044fa873516ea25cc12889651895315e51a873516eb2dd40744c5593ea27cc36488470fc60ac451f8943146620ec141856b1131312e51a82b1108e21dc31d87530dfe026c25c8c2f0c461a045a18c4b05dd314e31d875298a324340e64c4f95122a1417786810f262d0a626c90d07da2202625ca8d1502014c624c3cb1781311e51d8b6d0d6a123c4908767140f281c1414c458c46211c25c887716c7026c31d8b62969727d447288eb144a1cd4158879b108e168c43b84c10c762f043a980e90dfe18fc04d8b4a947f28fc30387689853162c19f850107aa172c32789f5118a0944081816709d22d4c31184b901361bfc3a9863b10ee211c1588a3518521cd2621c93d12822832620c3eb14ca15c260dcadf183530fe4738bc101d218fc43f84db01761f940678734987b00ec2128131144a0cb44264a3789ea0f3c17580b5038204f413580270a2a1db435b864f04a2172c51b8c3b87aa11ac280858b067d2c464238b1108d61e4c51d8b5302cd30e606a83c90e7e1dfc45c8a02986f248461acb151867287c58b4a3992e627545f6825105d6040c32785cb07aa140419f858b074a11ac15889f71471283e5078bd0986318b41a04c2f83521e4c5a9816712e630841288c2d89720772615c92315be2964440811b10461d242f68a4d14e21c7a614c68504e211d45bdcb7b0a0925ee575887312f613325e0c8330bb228a25a5c4b910fe188c5a54c0398062f0451b4b19928628cc58c8282984f06a42744c2592ce2d4c0b34c2392e628fc12887e3064a0a6c2bb85b308a601ec24d4a1193ea27c4502c211140a2c3c5084b75819e2dd2610cb6b0e692cbe3468b2e983f26bc4d689651336265c31981f30b762b442204c1d809e158c0f94c1b8dbe286260cc3b315661faa60acae5151a305260bc6af0a7203ea60ac7411506135a609c7930d013046108856a981f0f3c50589d1034d30364e189c50375302e14b88ab13b530260a18818980f2b944e0831b08dd2e2e17a8724948f0ac45ca81c1027a09ac01385150eda291c3278a451715287e4f689f30702287c1414c05868218b41504c0392420a0a586c3dd161a14aa5aecb5d15693006012853b10e52e8e5eb893916292ef60a68bbc93ef27dc3b484c317460e5a5ccc3ab17320bba5ffc30f01392e8e4fa8ba3127224ec3268283161e2dde18e821104ed))) (q (ReplayFast.packedGroup 6 0x306e4df8c1a979f24845e74bcd97ee0d0a590caeb06ea05a44074b65921a2a1c4404c4f824e1eac3a9494f95ca014c10284d6978328942608973178209c40b34c4d95c21ae251dcae107e52cf65548adf03ce2cf2591cb230e492fb65f682eb0b160e9423582b113ee28ea5b6c2f50ca12c3e0fb8265185d2e3620e87530c2218ea61cc0d701ba03ea5b3ca9d061e1b1a45fcaef01d92d262a6825907922d2445f88bb16cd2d265a48c38981319bc368834918112586013826b142304f4607c1c1172b2e5405a82eb181e09dc50883cf12c213d25b5cb6b0e6928f617583a4980716cc511c07b148f126c610c4530aee2f265e48353184128de0948b5396a628dc61a8a4692c330d41584b5393ee28da5e4c0370c460c945e44a039406188c25c897104a1280e501896316a5280e4b78166979330941284a0f8bb6283c1f0496d92da2f24501496d92da0942501ca0312c22d4a501c96b02cd28865108a02987f281461f84c0940b281451188c711762fe2502c8c317ee21325fcc87b145930964b98c2497ef2fdc5fc80c30f520bea5fccbf90e561bf40614bf980021f1417d4bf797ee2fe4000851105f52fe639582d501852fde061813b05f528be583823e944b2cec0f4897112da168c432879b144a2132617cc2f0cba30bc4b98c250c4600dc2bb8453093601ec2d9899d145e0ac414d87e317ee0f845fc85fd05f221644eb8769140a09dc601846b108e21dc31d87530dfe026c0d4879309d20e140fe856b13a628f430389f909c60a5c1908997167607a44b8896d0d022e344b98c2503521e4c3408bf707c2275c3b489d3147a181c587850b070224ec141831d0cbe2a344e489c30d6a06544958b6d189a253c1cd8127189e285c04a8af9066e2a14223882900bd2e36326893f05061cd418e86850cbe11d41d5811902ce015c5c68b650a0a14ac1388b2110ca0fec5e68973184a1e4c34086fb0d692f365e68a83107219b25e6c3d9151a2b6c30b4a2b92ce30e4515897307ba059a61ecb0110212db657d80d316ae2a640934c2f934e30ba5fccbf906f12c4612d834512162c42617cc2f12e6309431180370aee114c24d807b0b66267451782b10536275c3b48a0504ee300c38d803508d6211c43b863b0ea61bfc04d81a90f2613a40fe87e317ee15ac1f089f909c60a5c1908b3b03d225c44b68b6d12e630940d4879309d22fdc1f08379132e2cec0f4897112da2c3c37b850b03a61fbc1c08581092e223439a8681012a1a14627847507562b6c052857f0232059c02b8b8d16ca1414084852b04e230f4590858f10ca1edc1fd866d01ba29440cc89050ae12db632689390f820b4c1c08735012a1a042858685189e112c23a84010fde0eac56d80a50afe04640b38057171a14140848271187a2c842c788650f6e0fec4aa80dd0cd930be4b98c250c4600dc2bb8453093601ec2d9899d145e0ac414d89d70ed2281413b8c030e3600d4235884710ee18ec3a986ff013607f43f18bf707c2274c51e860713f2138c14b8321185e31345b6864c989b2c3c626850b070224ec4958bcc989f27244e18127154e2b3420c4c4d86f227244e18b0f0dee142c2fe8381151e2d5c53b8a99024e2a9c20c4b6d97ee0f844eb876913a628f4303899712e625c44b68939127e0e0414187350a160c74225865f0fde1ad4283816716ca14ac2a28adb00552c4634687b7005530be4b98c250c4600dc2bb8453093601ec2d9899d145e0ac414d89d70ed2281413b8c030e3600d4235884710ee18ec3a986ff013607f43f18bf707c227e427182970642265c4e489c312e225b42c086e508020e04093850b142e112c5878af90fde193439a816716ca14ac2a28adb112128be4cb8973127a0e046128623006e15dc229849b00f616cc4a087350c9a28bc58787e30a160f845fb4a2f933a266c4cc86c9053621dc158863b11d2059c3a9852b0dfe026c5b24c0f879e303c5178768972314fc1784c359286250449e8c3494272c2431a4b4f9306261427c4b43924629645338b42968b259c12884b90c462b644b28167168a2d3c3cc82ee987703a461d82dd07220424509879b12ca25ac4b78a2d144a21340f488650afe2e4261dc16707ba11744198a270afe19b251cc97304a228e4081893d1282193c61d8c37147530ee61d85ca96d3033c5b449cd95e61cbc4e64c49923e246c49684710855286e43284ee96871c7c5328181149a11341304c5b9046188448a48f98f02104413c837b03f61b340e4805311fa23e44774bd789be1042621c9b9136e26ec4fa89f312921da4621896b136e2f5c62d8735019e1f9405d84db10fe18fc5a180e905de284c50d879b1449286e4b2896b145a07a44b7884d10ca13044198c5b14360fec4dc861f023a21645eb8c490d0227d462b82b1137630f42c789b70e6a30bc067809b0fca1bfc05d875309b618ec43f88770c7e2c440748b6d0bb21ad46268a870cda1ddc29588d9028a23ea621c9211886313c1418bd105622efc43b863b0ea61bfc04d8965184230bc1a986811846181c41d865f11321ad41f08195141931264dd896f12d625945168c3d0b1e07a44dc89b7151a1cd45a180cf05de1f9454080bb09b621fc31f80e914261e6c512884d10ca130462484d711b21bc44838bc098b7259408e8c5b09d225cc12889b9136e27d44f986230f26) (q (ReplayFast.packedGroup 6 0x36864758b1f1b3f266c4cc8b5117f12c4635188e91a9632644758b4914362c7c58e8ba894430144206877f109a163c10f86c10bfe288257fcae515fe2c42585c87b00a22c2a602c4f115a6305460286f096bb0144206877f109a0cb45ae4aeb80a210343bf858f007628825dec42315d62ef2623ca5b0c5a00346234d9d921e18b429888529b37296c26f88a7188d2e764a38117104a2e726ccc90f016e05c44294d97921e20543f3885298e312043eb8c709b2b0c3c1cc8c709b27243c2b783ad10a5364652d84e70bda311a6c7ca5d09ce0cd42d34d8d921e139c33888529b17251c35583e517393626355866118e1361e52d8181188d361652d8177188d360e487823b10a536064a3827b173935fe4a38091173935f64a3856d1739312632088db18912ce64df8adf1586262c5548ad30b42104c3a88b3904812f1e4a38549178d35ee4c88ad7050935e64c88ad70ae92ba64e28ae90f8535de58184069aeb243456f861a9ae7243456f8880967f2b9459f4d7191a62b441c34aed923e2bb26b7cae3010535b65468ae50c2d35ae5468ae500a535a65468ae50689359e4868adf110135964868adf09b9358e5468ae5039135865468ae509ad357e56e80ea9abb2b742534d5b95ca27042374d5995c607124e5cafd13960e326abcaa915be1c9a5afcadf16bd35565548adf0fd925e656f8aa912f1354e56f8aa90481238656f8aa908f12bce57988e110ad3546028840d0efe168c5ae4a378e6a060c51b853f0be92da639a8b6903052e4639a8a3717212e061778b810692110a521c2ef148602ec26d4ba982ce2ea42954b0d961a059a604cc0902cd353e0b3827105b92dae0b383dd08b92f9e1418be70d692dde5bb8282981f0a0c170829094470ac420e8a23108e012a5c9c2b1006a2e4c1d24a3d85620f3c51e4b97972e0ac2601cc0305360ac2610c12703b630843d580e4948f291c0fe8126968f049c6078b46942328442ad81da97e7076c5f98c2092c3094402f89610f96040a616c2510d0230b45b54b8f84a22e3c0814d4d8a5603a42ec4d4b806214aa6a4c381012a142c3544bb997720e025e9c0950c9a2f4c3544c11982202525cacb9509a210726a3c61108392eee02f8bbb17912fd63b48bf5034d28263b486b51412130a5d0cba10ed135163b4803f00d9350e3d281a69417282c0d34d41806a0f3c2f34be3806a1d1c38d4b5396a62f8a48ac62d09ca2452526c62d07a2293269fc62d06bd34f631686d29a77137c06d8a4c9a73137c0e74d3789be21b269ac4df0b5d34ce26f80869a63137c10a4d2f822e20ac08049db822e120c4ed49b5822e0f8c4da4d2d822e22ca695c3fd030a276a694c3fd01ea26d2462c3fd0ffe231254ec3fd0cce2a72693c3fd057534961fe86189a470ff41c74d2185ea0c0c4ed4d1f85ea152c4624d1d85ea02b454e4d1b816e048448a48ef816e1bac4774d19816e09845264d17816e213a68ac0b70b25344e05b81c2928b205439889449a2320543c5891496af205420d8b569a1f20540f64d0d902a1642685c81505452ad624081e115693426240815f1539341e240884a9a0b120410e4d0389021f32680c48110d52f46187801f17a133fe18783ef020133f61878689118933ee18780c699f30c3c2e34cf7861e102a67ac30f070533ce187887c99e315bc0fd88ee99df15bc16f4ced8ade1152675c56f0ce533a62b7856494e7139c00b8a7299cf139c0ec8b5699cb139c3a48a4c99c719b410f828c99c319b41c883fa944f19b44198a26943721342c7832d02612d26426858f14362d224fcc6ab0f1227e266fc6ab0022276a66ec6ab0ff22ad266dc6ab096626d266cc6ab0b0a2a7266bc6ab077528ce45b8a3299ab1b645ab4cd38f1a2d5a668c12516ad333e2fe8b56999b03244a24ccb88fe2512664c2a914e5331e0eb8914998b0d3c48a4cc3882a2452622c785188933063d388ee997f04e44774cbd886e23ba65dc693149932e62498a4c996f01645264cb5823e27e2659c2ad13f132c620b89f8995f025c0804cad8e6e276a655c543156932a61ab8ab4994f1d7c4da4ca58a4a2a72651c70d10753286434862e993f063c3f14c9d8dfe026a64dc0e905b932661c88108948721fc5214a21884a28825aec79b14430d745104af595ea2d740914c2b968630aa5b2cadf16c930065758c00982f2b6460b48fb95a623ea5fecaf517f9325e57a8004992b2bfc02a4aef95de0f7a649cad9104d324657c84fa991f2be40fa4c8d95a61bc2645cae10975322656c86ae990f2c1c2234c8595ea1062641cb070ce9320657a812298ff2b6403c4af795ee037a63ecaeb067531ee575887298f32bac0dd4c7795d6011263acaeb0999231646283c698e72c1c4414c71936202a2637cae103c931b6583853298d72c1c05f4c6995b61c2a633caff1121319656c80fa98c72b6413e4c6195fe066262fcaff093d317657f831698b32c1c1634be995d6203a5d3caff0b9d2dd657f802a98972b4c0ff4a3595d618e2623c9230e3d28a656987ac988b23cc38a4a3195a610f250ecad30a053156569813e946725243564a3f95de1f4a506caef0449308e5778658977f2b4c0b64bd19292222a4a7ca8d129d314656f8c50981b2bac6064a1995be286250bcaf5142d30665838c18949b29645264b57951e2d5a620cad91881) (ReplayFast.packedGroup 6 0x2e7c5ed8a0f16f6187c42c8d4f1782326467088e51436236460a89071451309e4d189a7133a25cc4b889d7167619742bf80a5184e30d45cf8af7175a274c5cb8c53193a06a42748bdb16f6353c5e08c9911ca286c46c8e33186a2e5c4eb8b9f141e187c57c89c913860c3437c8b9a9c67288c7198abf133a30d457b8bad13a62e5c6298c9d035213a45ed8b7b178225cc6a78c9913ae2e7c507861f167625c44728a1b1372236457c89c913862bf450b8dd30d2a2bcc5918acb185e155470a8d2d00152c8e4cb8967164630bc27e89eb173a36046be87c906ce17545c58e3113fe111413989cb1af22902719ce33186a2e5c4eb8b9f141e187c57c89c913860d8c1318b9a9c6724845034b9b95e6374c50b87631a5b38c42228d2c975b275c5cf8a0f0c3e26745228af912e625c44e489c31676202444480711242281c5d68a17159a1d8c5cd8d4718a632745dd81a91c6213a45ed8b7b1a9e2f0464c88e51436111446c8d2c975b275c5cf8071140e2afc5bb888901ba2024507899d148a0cfc57c8c4f148e32745dd8d47035213a45ed8b7b178226e45d689d7173e283c53b8acb163616044988de714112eb65918c2f162e13f44f585451b0235f46c58bad171638c42f58e3313fe11146ad8389160a30845048ae3008e28ca696cd2d17e52c8e4dc8abf0eb215545178b231c292bf64dc8abf07ce2e6c5f28acb185e155470a4bc5978a285a57bcc35133a28944b98ce11a9e2dec5ed84e9035232746298b9713a624844b98a2519c2353c5bd8bdb09d206a464e8c53172230244cb8d4b112e338c4eb8b9f133a291419f8b8915f227244e18af7189e285c3b18ab5170a0b3c2a98d47178a281a4e9c9d31bc12ad659d897111ca286c55a8e3095ef275c5cf8b7712e628946708d4f16f62f6c27481a9193a314c59d8b911812225c6718971132e352c4728a1b141e1fbc4ce8a45067e2e2457c8495018a1efc3a58b851a8e281c55a8e3100e617e47198acb185e2c6c3ac8af715fa2dd41888a089c67275c5cf8a0f0fde27fc3ac8b170a8a2dd42278a08956b327446c8ab49c632e9469189c51386259c4d9cc0d154331d41458aa0956b275c5cf8a0f0c3e11146968bdc984f2674522833f1712265c512897317c238bc4908c271c5a2fd45bf899d148a0cfc5c4899715f230944b989c91386285c55a8b7d1b7e3274444807118a636f45e28d46956b2be44e189c9142e26745128973172e314c64e81a909d22f6c5bd8d4f17823264670888900e2288c5e28b3b11ca25c450d8e2d17ea2dfc5038c110896187c7168bf511b22cbc5d54c279ba603746df8ce1172e353c6298b7b193a309c5ed4dd3948a0cfc6128a47189e374c5cb4bc5959a2e6a696c3f114512e6e1908b9b01ee34b45e283e7158e25c455f89ff04e61d6461784fd1b0226cc55a49ff957e2bdc51789ff09fa30ba717ce2d13a6350c5f14e2d984a2d2c6018c531ba538ae4e489c31c532b3c6424d9588e232da55acab514ba36525facc9f13a6275c5fa4e278e822a0c6b58e259926388e69886cc9c43083c4704af79392271457b4e1f9b6a23ac4748d9f132e352a70eca511911386e61a84f49c33160424b8cce9c2f2b0c4704e15887e356a54ec99b13322a726cfcce11b3d384e3dc88e09c232d4c5ed4e0f8df606546194ceb83ce1e64670896295e72eec629899d172d323e46b88a111f5325e5f58c97191e0ec415e8ceb15e5323e5f58c970762323a706c48b0f06093c63c8a170d622ed25e4c9971619292e5258bc89c172dfc5d04e0998a62fcc07e8bba9c0f313c5dd4c5d8a8a3172702ca8318c9380e6c9806b18b538064d68965106217ec6ab88e105162a7a6ffc92d198537f64988bf09b532c7c1e58da89bf726dc6fccac312f137de4dd8ac3167937d645e88c110f63542601c99d180537ce3b38d849be321644988581084e333c5338d6a9bdf2d045214ded953636126f5c8db14aa32da5f6c58b17da30d45ec4de9936226b40788a3a9bcf0c446674bfb88962fea6f2cdd51bb6378c61a8b969bc727546f0ca0b1a81377e64d8ddd96822dca6d6c965140a36b445e88c11aa1376e5f189d51a8537664ec8a1f173e00845034dd7993e27544ec8bf49bab25945a58c0318a6315c6e9cc9d16f937464ea89d9193e372c5fa4dcf9472265c6df4ca19b96250c4a0893d19422e8460789ef13e62ee26e5cda312862dfa6e6cdb511d623a46e68dcb1b5937364748dc69b9733844cb8d4a9b93246c48e8c610c02317a6e3ca27132e2ea26e2c91f123624b42154dab91d623a46d589971b5a2c325bec1a9179613a45be8da49b8728946d68cde9b832eac5bb8db99b722c6a6dfcdb511d2352c5138ce1175228946d8cb7b171e36c26dec941127a36ee6088b711b7327b458b4db787a61a5c5038baa9b5b25bc6d64daf96a62f6c5bd88e9163e36ac5b98b41182628e45a4c997175125a62bf8997144e2e4447588e9133225a45bd8bdb09d22d4c51c80a5181236bc5a44969933223a46a68b7316822ea45888a39014a304a4b1cb4912c6163c2d1813092c7258c4b48a2c9b6b2e443518c0916f636ce51c8db189d22f6a6d7cd4b19c136b65a88b1c9b572c7c4748da9932e35326d3cabd1aad36964748bc0961723b44758bcd0c2a071c5854da3928224f42258bb09b43368447489971751)))) (q (q (ReplayFast.packedGroup 6 0x32644cb8d4b11d225cc6a78b7b17b613a40d48c9d18a62e5c5f08b9f16ee38f442c8c271c1e274c0a7809f1ad235ac24883d914ce333c6194e0f93ae26746db8c99132e352c47489731a9e2dec5ed84e9035232746298b9717c22e7c5bb8e3d10b2225c41c8ce3150635ac7078a089a0b34145d98aa118f12c3e59d8e2d17ea2dfc6128b0f193a314c4ce8a45067e2e244d38b3b1c5a2fd46138af115f227244e18dcf1676309c5f08c9513ae2e7c5078c9d133a291419f8b89134e265c59d8db7184e2bc457c8a251392270c41c8a17041a272a50bcce11a9608345c28e310ec6285c7278c4e992b1edc4e94dcf981a2e5c6d28dcb16f621645ed84e91b9e32746298c0d184e20e43db8e2e9b9f373c5418d6b1612053c717820d170a38c43b184d9142e32546e986f91a8e0cac0778bdc961f06a45be84e9161e309c4eb8be1173e2f6c5078b7b1c9a20e43db89d2961f2c3c4eb8b9f17b6283c5bd8e5317812c3e5ed8b7b12e6353c5e0899d172e269c59d8c2715e22be451289c9138608343db80ef1ca62bcc7178bf3089620e46708e310ec6136450b8a4704c61be46088a23161e0cac64a4e5390b2187c46c8c8d120e2bdc6b08c8f1ca3299465b4e4f8c3e23646468af7191e37aa726c8590c3e28944b98d4f1782338460a890711b232325b2ce0f1ad5303661a89f7172d36de4b98b9118112ad664e8b9718a52bde469897112ce23940d58b5c9737113c188874f1b7527c67168bf513ae283c6e58b9f17b62f8427481a9193a314c5cb89f113ea2fea610c92d079938fe1cd8a99199d38d652781c694832ddc725ce4b163538ce5b88c111c9724e458b4db5962e2c4a485c697167e242c5ba4c27933a269c6138db5072a0a3c7258b7b1c2238f43f78e331c922dea719cbe11c5e38cc7168bf5193a314c5cb891d12362c645ba8697175538ce0d484e917b536d6613899d184a28944eb8db5107238cc4b98b911812265c4ce8d4f16f638446a588e917b6290427481a9193a314c5cb8e3513a538ce64c8b3b1c6638b45fa8e3f11b238e271fc9211c5e2dfc46c8e3f1782390c71d861f189538ce6098e111b5e06a45bd8c9d1782314c5cb8be1173e283c30f8e449b6b265c6da8c27134a269c4ce8c2512e638cc6108be112422e5c6298c9d035213a46098d2d16762eb464c4e33984e2674522833f134e265c57c8c251392270c63480f3095a2cb450b8e3317c2274c5cd80dd10122e0c0d48af6973725cc5c88c09112e2674522833f1712265c57c8a2519c2338c6a78d4b16f62f6c27481a9193a2ad45cd4e49933a30d45ed84e9035232746298b9713a628cc71e885912e62e446048997144a35ac5418ce11c6a352a725cc25144a25cc4eb8da51a9e2f046708e4b1b4a2be406e880900e238b45fa8c25145627244e18e49184a275c5cf8a0f10b236dc4eb8b9f141e0474522833f171228ac4e289c9138632745c28c53189e2e5c50b8763174a30341fc85a118ea2c045b28b991c6a3842606c413181936de0d48c13150635ac34b8a089c932f844908b971ba62bcc5bf8c53142e32743b181a9174a13a46098bdb1506391c7248b0116ca2e643a88c111b6e112c42c8d6a9c9738bc4e98b9718a632740d48c131506282461bc9d71c5e2e7c5078859129e35ac0ca8c369c9327144e18c7d07f231d2723c11d17ae38ec3668d6a9c8b236447d4e4391ce23645468e4311ce239446c8a8d120e24240d58d69038e04541508d0d14b2364c48a855d1c81390e51485b50c2621e46898d0d00fe2bfe6b58aff14c620147014e41900a2dd271fcb7b1c7a187c6254e3d9c5a2fd46e58a409c77112c24b82d3176138e64eb8b9f141e187c6254e379b1611dc6354e3594662f843f788591ad20f644858b750b0230da519cbe1092e0b4c61b49b392e6225c5c88c08948326744eb8a0f173e2f6c5f084e916c72e5c5b181a89b6b38b45fa88e91b6a372c6a5861f19322cec46c8c4a9a5b34b46bcc973132e289458f8ba917b62dea696ce2d17ea28944b98bdb16f6353c6708a831a5a187c2da8613141e34344a78d6b17e206545d54d2d91b223ea610c99d148a0cfc5c4899715f228944b989d7173e2e445078c090c3e216444b8b23035232746108b230352275c5cf8a0f10b22674522833f15f227fc5bd8e11150628244a78d6b032a30da610cce119c6353c6a58b3b16f6384461088e711ca2cec4eb8b9f141e187c4b889671a5a2e146bc8a08984313646108b8514822822610c9c51386259c3c18c210446028c6828bb3136530864ce8a45067e271c4e186c313d623646178a29120e0fc46b48bdd16121dc464a4a4191ce23944b889671af32d545ae81ab1439272e5418c9d18a6275c5cf899d148a0cfc5c48af913922e143c18d2d0ec62e0c13186f91396351a59dc9711676259c575ca1b117a23044618aea9397136450788590bb6253c6b58b09192a06bc6178b1713d630445658d7c93ff187c5c4897312e2272459d89671a9e2f0464c88e511ce286c46c8d81170a34b43b18b8313fe2d740d58a3093ff003c6f54d8191b2239c472861f146206ac0e38b9d949e3652696c7831c612c8e6128af789d22bdc6094b9b989e12545c24e33933a30945128973172e374c6298c9d035213a46098af71c5e03746708bad9a9e2f6c5bd4af7944a25cc4b889d71676) (q (ReplayFast.packedGroup 6 0x2722591c9971645338e2008bea96472c8c6718b3b1b9234b45918ce3167637243db88d9184a309c7178e2d17ea24845bf89f103a6187c6e78db7144a267441c89b31a9635e467084e9035232746298b9711d623b46468e051882232471a4c2591b2338c6e78a2512e6275c5bd8d4f178230945bd8e53178130965078b9f1c5e20e46708c251506241c4808d611c463102612cc8d180a01344818d31188134b652287b711b2373c512897313ae19742bf8e2f173e30345078c5303a632740d484e917b62dec6a78bc119c223944738c4102ca071c52788a1196d26ce4ce89b29b93372464e81a909d22f6c7168bf51646338c59d8d2d1b9232744908b7f133a30945be8d8111b2373c512897316f6353c5e089a7134615fc47288e719c228742258a0f165e16d443c804d1a2634c403f8c41120a059438e8c6118ce071c51185810802293c6728b1317e2374c23887c11c562bcc60884ff15f92cbe7168bf5165e2eaa6e4cb2319c62cec6968d811b9e38b45fa8c5312e224845bd8b7f13e21fbc57b899d172d2bde48e891b18c136066c08c0d0cba38ba6c0cc53193a06a42748d810cba38ba50ec61f03a628726c0cdcf144a25cc4eb8b9f141e187c0e98bdb16f6353c5e0857f1b0134b65918ce3167623646e78e2d17ea30945228d2d15ee38b45fa892116fe25c45bd89f10fde37244ce8b9695ef314c64e8b7d12422dfc57b8b7b13e2187c6254d2d9646338c59d88d91646338c59d8e2d17ea34b45bd892116fe27c430f8c4a9a5b2c8c6718b3b1b4a26745cb8c53193a06a42748d2d1c722cea696c9211c5e20e46964af79c5a2fd45bf8bc115ee38ec7214af791ce2a3446c861f0fde28a44848af71c86318452c82d3092e20146668d99198525c66d2899d172d29166128a25182636bc0d48c9d18a626745cb4c27981a309c5ed4ce39b6e25cc64c8d4f133a265c5bd8d4b136723a45874c65950e3192682cd5b164a3882591c9971646274c68287b71346269c4d98dcf1b6e225c4b98b3b1932353c6a58b7b1c2215fc6718be112e62cec64c8d4f16f62f6c27481a913ee291419f8b8906ea2e145f0892112e62cec64c8d4f16f62f6c27481a9193a314c47388e513ae2e7c50781d313ee29146db889712e2259c62081650e3a28846a38a4f11b6319465b8a8b001e281c2d48bc49a0b268c4d38b2313a626cc5f08dcf1b6e225c4b98d051932353c6a58b7b1c2215fc6718e0f17c22dec5ed84e9035232744fb8a45067e2e244eb8b9f141e39345c289ff11ce23944eb8be1173e283c3f781d3124236dc44b897112ce310448281650e3a31845108401149e2f145194d0596762f844eb8b9f141e187c46c8c4a946728cc63249ff98a6275c5f08b9f141e1fbc4908b7713ee29144ff4e4d91ce23940e98db7112e25c44b38e4d144238c65278aa191b63652726c165188128ce5458a0693ff27fc2a283c3162e351c50f85a90b02281c4468ba693ff275c5f08b9f141e1fbc4fb8a45067e24845bb8c6118ce16042008a1f189e2c5c26487c1140d36066708a1d943a24046204e0f93ae2e7c507861f1c892c8e4d98b2312e619747088b7b1a9e326459d8e0f17c12c8e4d98be113ee291419f8b8913ae2e7c50781d31242373c5128973134e20e432e8b231c2206a45bd8c9d1a9e2f046298c9919c22cec6c089ff170a0cdc21a8403189e351c5038a510e3a2a2c63149b3932e26cc4e989d717c2373c5198507141128ce4e98a3313ae2f845cf8a0f0fde24845bb8db7174e319c7268b3b1932352c2a289c9962e160450f4e4d9466275c5f08b9f141e21644908b771ad2257c58b8df1143d26ce5f089f7148a0cfc5c489d7173e283c6e78db7112e269c4d2883913662dec5ed84e9035239344e48e0f17c1272659d8ce313922a845c28641141127260c688a115e22f844fb8a45067e2e244eb8b9f141e090c49089c9138e270c71889d70c822822718cb851c6234143b186c3170627ac5288bfd163539364eb8be1173e283c42c861f12422ddc6db88971c9a338c5418b649c1f275c0a28a089543275c5f08b9f141e21644908b770806281c542894f1ad62c5c0108a1e96cb2d945044e4d9676236462549b392e6353c72689b2961f2e5c5ed8c2798a613a464e81a89367326459d4d05938a270c4b38d049b9f26746128a251b9e2f844d98dcf17c2265c4ce8c27161e0e541478e2f029e2a84522833f171238b45fa89731b9636fc42c8a831ad52a865cb8c53154126ce4d98e0f014a304c6d78b629543053c64e81a909d22a84507885917b62dec6194aa19c5a2fd42838baa9b9f26746138c2513ae30d46e789d7133a309c5128973161e0e541478aa1035213a45ed8b7b1a9e33845418c9513ae141c5044c95986e28226e7c9b31c1e0e540528c13035232746298b9713a6141c5044aa1986a32746298b9713a6275c2838a08986728944b98d4f19c22a0c6b549b392e632646a78b7b15f2275c4ce8997134e268c4d98b911c22302432e857f1a96338c4748bdb09d206a464e8c53172e2f8449089d3173e03744448071178a281a707cc27161e2cec7078c2518662f844ce8a25193a314c5cb8daf0cba1edc7174c338352304c32e87b71c5d34161118d0501452f164ce8a45067e27244e18c53189e2f146a34e0f93ae05145044b0f92422c3c4eb899d1b6e) (ReplayFast.packedGroup 6 0x26e44db8963185a36dc1e58a8117452d1661a89f7172e314c64e8bcb16822dcc5b5898d12662b1c586896d14062c7c7248bf911b629645168c3f162a187c5a28c3513ee2e5c6298c9d12da280c7248a2d17f237d446d8a5911722c5408e861f15b230d44fb8b97191e37ac47d8cb7148e2bc4248820d01de29a45328cc315e6292c5f98e091aca243c6c1812f049e081c56e8d3318f235741d08ae11a02341c0f98c3b1ab137d61478962968b36dc55485090afe2d1461685fb166e2a344f889f913d6329c147890f12c6330c24888fa974732344838d60962b2c5449d8ba2926730d44fb8b9718a63274501896d126627cc5e58b4116e62dac58f8a271c922fe45cf8a0f1c622bcc4cb81d318a632744b68a0316d62c7c7248bf9149e28b45e58c3f1bea2c344c689cb1b6e26dc2848423143a258c3508413177e2c9c456801314ea2af455b8bb3185a2da4600874108da2be46314933986a27dc5cb8c53193a2f2c5a08b7316d6289c4998997186a27dc5cb8c53193a25b45018bcb16822dcc5b58b1f1c9228b45fc8c3f161a332442c8e3115e6272c6db89b70a1228744b186a1164e2af455b8c2d16d21d040ce89b2926730d44fb8b9718a632744b68a0317962d045b98b6b163e39245fc83311a92279c4f289e316fe24cc49b893b162a38c45798997142d33ee4568b2d0be633ec64289cd190128762118e3103a6187c52788db091a32dc4b38ae711422da450e8a31156e2be41f88d5717e638245b08445074231e24e5c1d30c3e26346298c9d12da280c7248bf9149e236c5168bcb187e2a1c65b8c1715f2323c4b189bb0d4213b42098bbf00262ecc6e44cc997f6251c58a4a1798a632744b68a0316d62c7c7248a2d17962c34563898d142e187c6298c9d12da280c7248bf9149e236c52c8bcb187e2a1c6648cb7151a323c61680a512c5285e6db8aa9136e14242118cdb0bf610c43658b831aae18cc55b8d589a93176c5cf4b519a2e01fa6bdca6919c933d667a8bff1af526864d589af1592303e4f58cda9c3b1a5470e4b1192de265c5884d23935a2f0c7078d2297a7250c5e98c0e933f162c19f8b89175e2e5c4cf89a117f2392464a8b8f09d1392672488c316a12ebe6d08b7b17b62e3c2744d1f89da262c3b58d1e97732ee45d74bd38896250449e8bd313da352264ac99d172e23a45ed8b7b169130ce4cd89991c9228b25c1c5091c1d30062118c01177a370a5a4cb49163d351e57c8b2d19ae3274629833f1a8e2ed437c8c4f09162e0a5b1cc65133a2e5a5b2c933126e29ca519cac913d634a2593c98b082616845938bbe9a4726b44b28bc31a462a7c6d34e0f957a383a4ffcd8f14e533f64428cfc99472ca463c4b15941e112c1988b9f162a328c4f789f3127e2ee25d1c44b1745383e7078da69c9b355c707c28b11c12f166eb892116fe2b1c4d889ab135a355c2fd89a3072a33746ed80dd00e2291c5668c109af728ec62680991af5383619b8e0c944324946b3496794fa11b46494e438e8211b47124d1f88261ac45df8d1f002538965418e251ac138e6589802118212bf64728d809c572f2c6e9cddd1b5a377c6704ddd9bba289a471c8e3179635e2462c0fd040e2312597cc991796377a6c4ca5d1b1136065a08b731a99388e58f8ddd9bba2daa50cc9b70f32142450c4e538f3228626bccb4d161936de5a08a4293e3279c4f18cda96bb21ec5ae4c2797ae0132612c14b17a934b66eb89d9141e2e7c4908ddb1c762dfa5d7cc0f175d372608e8cb71ace2b9c5808c7a99fb09fc67e4dd993b22e7c5bb8a071bb2052c58b4a1f9ac218046b14e499bea2d424b1cdf512c531965a68daa93a72b6c4e94deb801e37aa71ac6b317c324bc6c24ded925e37b259dca871ac937060498d66986f113c1888bf09c7b0d942198bfa948b171458d4c2f94c629846614aef9b2e344259ac93119a928ae6888a631b4926ce5418d6092e329b46884b27964e355a5d8c44b032a1bec5d84bc1926238626d2c44b1ad6253c0ca8bb093872ddc16984971b71271e540894e938b2ddc2aa84fd1c9528965658d8a961f16046674b238b0224c44468b229b9f373c5bb4b239522333a4ebca9113ad373e13281f71c95275e2e28cce9c5b23641068c4a93a7274c4ce8e2d17ea275c6e7850716462dec5d58b19161d2c8e6e78af113ae0dd425485071c5a2fd44e98b23051e26944d38a2512e627144e389c31b4a353c5e0897115e633844d98bf31756283c0e98a2b137602145df85f3115a2ccc59a8aef0d861c5c4f58c2e9b9f275c4e9899d1b9e29145bd8e3d0fde2bdc5cb8c53193a06a42748bda948b38b45fa892113ae274c59180a5148a0a3c6e78c3705a61a5c24b8dc0986f28944b98d4f19c22a0c5e08da51ad6303608a8d0d0aba319c5d385450b022fc2717c6971ad5275e4e98b23014a29141478395144a25cc4eb8e2f181a314c64e81a909d22f6c5bd8d4f19c22a0c61b8a0893a72c8c1ca89d316762f844eb8507141128ae47388e51646373c51585a118822e640b28e3518c927265418d6a96772c8c0528b3b17c22c8c1ca89c91c9238424e4cb23072a274c59d89d717c22e7c50787ef03a624845bb8dcf144a25cc5bd8d4f178233844e48a1f18c224146204a1f97c224844eb8b9f16ee160450f8b17089e282259dc28f164527266338ba70a8a))) (q (ReplayFast.packedGroup 6 0x2ee464a88bb1bba258c1478e529bbb394c5dc8b631796162c19f8b89171e37744fb84e9192a2bdc4ce8ac1117630cc3cc8aa915b62d8c46d8a590c3e2b1c4c6857f182614244db8a8d1aae303c4878cc30922312a57bcb631696162c19f8af715b6327427488db10b2187c5c4893d1282250c6d58bdb162e15fc41c8b991826398c6f58e4f18962c246278d430f6e08344e88e5d170a2f1c5894af7933a2e5a729cddd0b160cfc5c48b8f17722d8c5e58e53117613a464a8c331ce22bdc0f389bf131622f46df8ac71c622e143508509082639045df88ad00262cdc5af814d004a370a57bc99d172d33262098cc89ce322ec2748c9518662d8c2c5833f171239c456d898b09d2236c6d58dbf014a2f6c7188c1317322e144dd86a109da104c5df8b2915ed39c64ce8b969ca713a464a88bb12c6267456d861f0b160cfc5c48b9711d236fc5278d709cdf223c3e38cde9773314c64e8bb91c560a3c6298c9d177238ac52588bb12c62f2c4c68ac712da280c5258e49145a267446d8a591bba216430f8adb0afe30b45468e6f1b6e2aa44db85091ca6303c4878cc304ba39c2739c20d189539c642c861f191a32dc6008a651ac139be5408c8d180235825dccc53193a2f2c6328a4b11b622ec6ee8e3115e62ee44b180a518a63274616841314962f2c4dd896d1406392451684ed13121a845df801317662cdc4568ac715b62bdc6db85091c822d7c0a6802519bd2bde5418a4f03a6381457c8dc89773293c46d8cb70c3e2b6c4508c4a9bbb37744cf8c53193a25b45018bb51cdb39245fc4e63950235aa6eecddd051e22ec7318c9d18a6162c19f8b89171e13a464a8c3316c637747368adb193a314c5a58ca1014a36fc1ca8c1317c62bc45dc8b8510120dd4685826d15ed39b64ce8b9697732ee435089bb131613b45df85f3115a39ae5418a4f117a29346498ad719fa248c6e14e699c9228b2664cbbf1663004c5988b3716be05346644d0b949e236c6854a4d949e236c287830114992ee64a18941127a327c4e889ef17712bc652788db15e2104c5c284711012346403f8af69ccf0fb46154e639bba0a3c73149e593ce27940374e6593ce27941b04e639cc638aa69ec6a11376262c55481e70a1207cc2188b7919b617cc3cf8bbe9cc32a0c6b24e5f8c963812731cddd12da280c5da8e49145a2f2c35089bb158e262c6328c0313ee2b6c0528395185a2a0c7318b871c8236dc72f8921151a293c5a08e6116e634f45864e639bba2f2c0528c2d072a2b6c63289211cc62a0c7324e63961a2d045b94e4193ca279c554850913e210c41b04e5f951a236c52c88bb1cbd39966018c9f1a8a2a3446d8a59117639947208e631ad604546fe8a1c9ccb2a3446d8a59117639745ea894f125e2872720ca8d11b6296445d894f0a8a0b4c6868a1d0aba12447204e6397aa1a5c5f34e5f9262125c72f4e6191b6296445d8bf1199a332c65c8d9904ba245272fca1d1ad539767058be29a7b2a0c5468a4f138e0f647218d3c9cb724b428380d893ff1a845df4b8793a22e1a5b2c147156e393269eca4f14b222f4150840f1a7a2d9451089fe939b11c47168e599a7601326eecddd193a314c4cf8ddd193a314c2c5833f171222ec5c784e9192a258c72c88e917b62dec5d489cd144e314c5a58ca111b639547274e599bba3274629899d172d395e3098d11125a2f9a72ac8db14b222ec2da861310f2364c1808ce514d224bc6884e4f95b620e462587b717c533b65598c80939b23a44e68a4f15b635c646d88b9191a312c07788a11ae233b465c49cd949e236c43c830119c9285e2468a8d11f632342488907143a30526eec96d14062ed47248bf91176258c5778ddc999300946564cbb8f6e28a24a2c9b71aad341e6838a8d041a236c52c88bb1896184c6cb892f1a212bbe4b68a03176a39245fc8bcb0afe30b46838a8d18ca236c52c88bb15de2a3446d8a59117616d430988791a1a364c62d893104ba3394532894f12422512577cc4b191a22842488a1d180235845328aef197530064838d78943b04541508d931229272e46d800f14aa3392683c3cb161a2d045b94c0f8bf6303c65a4d01879635825dacbcb1c45377645d8bcb1bba292c4b18bcb176a2d045b94ae191b6296445d825d191e184c6cb8d109a1711c45264bb5979633a44b68a03149639245168c65133a2c346db848d0a1226dc7128aa9131a2b1c5cb8a4f11b621e40268ce51a622b9c238800f12ce2bcc5238b6908461ff45538ab71aae17ec66b8b2d13e227e45678c84996b17ec59b89f1196938964db8509091a293c5e588db14b224cc7228c8d191e2bcc2488ad1120e240465d8a4d1c4a143c616896719262e0c5b48a6105ee08046888b79121e07ca642cc81190a13fc5da4ce99af231e65438a4f11b6123463c848d150e293c45c85b50c2601346748d0b1a6238246b24c79991a323c4808a4d0a1e324a704c9671ab9292e5e58e229beb0974672493391b2083447d49f7932e27da5a2c0ef07e228a24fbcc3513ee2e5c6298c9d168a2f2c5a08b7316d624cc58f8c3f1bea2d045b98b0d162a187c61a89f7172e314c64e896d14062dac58f8e4917f2236c4f988fb028a28226fac28f12c52d164cb8c3513ee2e5c6298c9d17962d044b68a0316e62dac58f8e4917f2236c61f8b1510b2187c5868b451376) (q (ReplayFast.packedGroup 6 0x16d4309804d17e2364c698893112e2324a6efc9cd1772300c6d68b1f133a2e5c6298c9d179630fc57e8ddf0c2a367c518861f11b236b458f8e411a9a2d045b94a3191b236b458f844b141e2c545a08b731a9a12340d58165146230fc46c85b50c2621e40268d931bfa26f455e8e011a46375c4908b7f138226c44d589af131a336c4d089a30cba245c5898ca91bb62eac188858114ee2d5a6fecd311bde24345438c9314d224bc62d4a3194621edc32e8dda9acb1c246b24df583a6187c46c8c8d189623242488cc3185e29b46494e41891a285e0d58c8c939b273464e8c53133a2e5a4e6c997177227344b58965145a25bc50b8e2b17722f2c6d68b1f0afe30b47208e511a9a2d045b94e419b5a236c6018b1512422d045b98da91c822a3446d8a59117616d43098df51b2634345328d11129e37f2720cbc71072376a728c8590c3e2a3446d8ae11ca22e8e1e58ba29cab2a3446d8a5911762a0472a88fb191a12444838a1d1ac127365278bb912d62594516896f15b627347208c9d18a626745cb4e41977225ac4b28a2d12de39044e08bb91796267456d8ad912d62594516896f135626b45978aeb131a35c46f78abd137a393470089a105ee32d46798b79183d39066168e4f142d273657989cd14922f2c64e8c53133a2e5a4e6c9cd15d5285e5978aea9c9f2a3452788db14b222ec6fa8a171c9d307e21f8c1e9ae3293c63c8e411ae12ee62c5833f17122ee44fa899f172e2ebc5c78b631c9213a464a88ed193e258c0858c1317b62dec0d98dcd15b626ec4c58c3307b62f2c5a589f3173a2e142768413177e17cc73588ac973b293c46d8b9d1a1632842878be2993f2ee472489f5133e2e5c2c5833f17122ebc5c784e917b62dec46d89f31696327c6a288e916c627dc56d8943177227d44cf8b970b160cfc5c48b8f09d22f6c5bd857f11e637324a1cc131c9e37343bb894291e72ee44fa899f172e162c19f8b89175e23cc72449439632250c48d891d1c5a312c30f8d131b96368c03f8af717ce1a5c5ba4e49933e162c19f8b89177227d45cb8e491b7e162c19f8b89177227d44cf8b97175e293c7248b8f09d22f6c6d589bb11da325461986a113122d8c5e588db13e62d2c64f8d4513ee02946098e5d16c6162c19f8b89014a304c2748395134e268c56d8a4f15b226ec4768c9518661a844c48c9d16962b7c5268b871ce238145788e5f00e220246278bd3170a093c56684ed19f62efa72ecb9903ce14246648b85173a342c28782a11cb936fe1478dbe9cbf293c4e580dd1cbd39264cf858b067e2e245dc89f5172e2ebc5c784e911da32545b18b4b13ee258c7248dbf11b629644f98c9f1a8a2c644a188ed15b615fc41c8c13151a38b4625861f0b6a368c6c98e569c932ee44fa899f172e162c19f8b89175e2e3c2748c9511da258c52788e91caa2b6c6b8499f932e267a5f1cadb07fe38144048be299d32d045214b4d969a289a6bcc19d1af1267e4cf8bb918a632745e58a4b117633a44b1898912da280c7248a2d18ca236c4f98e090d4226ec1478e2b173a2bcc2768e591b6e14246644e09933e2ee46298c9d1796292c45d8ce912c627cc4fb8e0918a632744cf8a4b117633a44b189b3133e314c72c8bbb08e22ee464e8a4b117633a44b18bcb11c6319446d88bd1852293c6858ce51a76143c40d811b142a39846ae8cc115b6259a50acc53193a029461649b3851e38aa704cdb71c12314c4c48c9d12da280c5258e49145a2f2c35089bb03ce14246648bbb014a30b46328c03149e342c28782a11cb938261478e2a9cbb2a0c5078adb072a38144048af71cba36945d54e5998a632744cf8a4b117633a44b18e591772314c64e899f149622ec6748963179626ec4b68a031c9228b427686a11312104c5df88db1852293c0528c2d16822dcc58687411346269c7048741151a17cc5ff801318a632745258bcb12da280c7248a2d11b6296445d89f315ce003c12e8a47143a33ec4d98ab3155a2854571819d1a422da4442881d14753826672881b0236192c7048e609cb30a3c7154e2d8f6e05147164ce9933e314c64e8bcb19d238ac72c8bbb0afe341c6164e2d97562bda674c99f18a639645dd8471193a25b45018bb9149639245168bcb11b622f445d88e3149e342c672887919d236dc71685090a1e0834632843f13722af465f8c6513ea12344b38a3116d22b441f8890117e6310438b830d100e288c373808b0ed62db46454e2d985a13c47164e5998a6327472c8aef1c5539666298c9d179639645a08b729cb32c344cf8a4f18a632744b68a031772292c7248a2d1796319446d8c791b6e39644db8509091a10fc5c18abd13fa0bdc59b8ad112fa081c5ff88a517e6356c4fd80ef191628c45b4804d1a62259a72ccc2d151a2b8472c8e2493fb26dc284843f17062af417b8b3716f2229440389fd1ab5390646d8879060233926fac8db14b222ec6fa4e4f951a236c52c88bb149e393c6fac5b50c2621e46c98df51a212f1e3db84271895393e52784f11ae123ce52788f31caa2b6c6b84b8791b62bdc6e58301196d39765c38e5c95ef2e1c5d08be29ca72a4c6c34bb9932e2ee272ec9211cb92d365a68b6a976b293c65b49cd91b627325dccbb9133f267c6298c9d12da280c5fc8bb51c9139ce46d8e729bbb24bc6614bb98b160cfc5c48b8f09d2) (ReplayFast.packedGroup 6 0x264c6c44d43927628246a14b9f92762e7c6a14af3941213d2593cb9f09e928360cf8a0c9217096c48549bf937e2c9a5a2c8d91689390e0ce8e4292570dfc6b34e2f89e238ba5c1c9b71705384e4db8e129bcf24ac6f34de9957637a259ec9bf16792cd61cd8b349b2b15cc6ca4e0f937a383a5dac8d71769367e6a58d9e92d32b944b44da7937a369a6a5cd4b11852c565028c32956f2adc64c4c4d9322264c6264c3f956a13d45058b1b13a22e7a57ec44b1b962f3a5cbc33f189d24ee5f78bb993a62ee25c0c25b02662adc6704d4b99c2239455bc9971b6538864db8ab71c412d2e320848e94832a146b14ce390c6338a6eeca5b1bb928f60a2848e91a323544688cc298af24bc62b499d933a248451e8a0b13a229045a54ba1933a2d2a607c99d181d2e4e4ce88e904b62e4a70dc99d0b162e4c70d8d4097572eac5d04dcb9b962e826d9cdb31a952e465c88b80996326746584cb3933a32ca4fcc99d13f12ad64ce8a3c96ff2dfc5d04e2b9502359a612cba1175627145034dc1951237026f6c8a91bd938be46b861f176a22846254c09978630226f2c8d70592312a4ebc92b13ad375e1008d5a98af2a4c14083011b09365646d8d9514e231926e8c6a70a2630626eaca4f196d23d654d89290e4236be07f8d849b9b10045a34bc5860229542008a9b17d5338e5608d52952b29540078a950e96338a5ecc50d162d28be51789dd18d535461f68d6698cb05a45f04c039376079c2848b5e9be724a45498df298a728e42748dad14f22a0c5ac8ce116e6326a604c5f918d538564dc8e1492c728144b14bf5963e31dc5b98b6a969728f45cf84f497430cc45d089d116962fd45dc8d4317dd2e865a58bf517722e845f74db38d462dec6d98b9118112d2e5a58c53193a300c5becb7d18c9230e46088bd10f6230c6a8497392e627645cf497392e62f645dc4e6d92da280c7364e0b9242382a6d8c8e71b622d2263bcb41171e304a63ecc7d0f1e31da588cd4109ea282c1f689d114112ee65dc8b11178a0a3c51c84e917b62dec6e68dad014a36bc47a8dd51ba221644b28c5716fa32746298b19150637546eb83951bca2eac0998e2e9c7f24c471f4e39889638e460889ed18492f165e2828f16212cd654c8b34978b265c5e28e2b133a2ad25e2cbc5162224ec5dc899d158e2e5c6298c9d179602946168a831b5a2c7c57e8c3f10b2074c4df8b4116e635343a08b1515e638c430a81651c3a324c5238a57182a26c44d589d5135a25944e78ae3033a2da455b8cf505ee0dac65588e1159a30f258acdad163e2d045b98d4d182a26c44d6896515c606745b48ab719ea0bdc7264bc5962224ec5dc899d172e314c64e8bcb014a30b46d68b1f133a2e5c5a08b731a9a2f1457983950e822a0c6018b15124234b46ed8d6b06ea20246064bc598062c5422585a1072a34b460183951bb62f146d68b1f16822dcc6a6874115062a3461f89211ad6389c08a840f181a29b46c987450922316a713c741150635ac71386cd120634c46ec4bc59bae24845bf89bf178a01c45618c109bb32a0c4df8e43182e2da455b8bc49277265c49d8dd915e62c445dc899d172e314c64e8bcb1c562a1c0528c2d1c8e04742b98d669c8f36b458f8a87187e2d045b98d4d0e820e54723493b9bde267455a8bca9bb3376464e8c53133a2e5a6eccb11177226745e58e2b172e37640528b109bb330b46018dad1bde2c7c6ec893b150e04746b38d49124a0a044978dd712422dfc42c81d3158e1d0460a89c7033a240c5b48c931882295c5288af9148e093c3fe8af51b7638641ca8dda927735345a08b729bb32a1c6d68b1f187e2d045b98d4d0e820e547234d49950e04746b3885903a62b1c6d68b1f13b235245a08b731a9a1d0460a8d6b138e06744818b691926310452b8a5115f2082c523824f0ffa2bd46ec893b1b752bd64d889ab159a2aec57a4e479806375c58a892116fe2a344868d2d1bb635ac72381150542103c6868d671b2615744978925122a380c3a28ce716ea15145f84935926a325a588cbb91622265c4e64b11947213a45ed8b7b1622236447a8dd51ba2187c61a8dad1c9e15fc6d78bc71072376a727ca3909d22f6c5bd8b1111b223d46ea8dd110b216540e9861f128224f447688e91b5a37347278a3909d22f6c5bd8b1111ea37546e8861f12ca315c5be8c9d165e314a727cdaf151a2a0c72784f1178e35846b58b0b189632346fa8145119623246c98d9d192631040fc814114be284c6b786a518dd2cbe46c8adb189619743db8de494573434546892d145528360608677146a19ac5064d6594f635924b5c8e511ce18524e6c9cd177236b458f896b12ca28b44b7899d172e314c64e8bcb165e30fc57e8aeb0c2a2364602861f1bbe15fc6168a1716822dca6efcc0510b2187c5dc896b12ca28b44b7899d172e314c64e8b2f15d623645e58dad163e38ac6ef8c2d15062e8c6c04a17963e35346d48a16980b2ee44b58965145a25bc4ce8b9718a632745978aeb11b227345e58c3f1b5a2c7c57e861518062d045b98d4d035630142bf8c2d1b5232342da861310f2344c686807f10722a3458a8ddb1a5a2bfa602cbb912d62594516896f133a2e5c6298c9d165e2bac4e68bcb187e36b458f8afd0c2a2d045b98d4d0356248446c8e2b1bbe12340b28c2d151a2a0c6028e4107b2))))) (q (q (q (ReplayFast.packedGroup 6 0x2dfa730ce1b17192bf64908afc9abb236c45c8d5d10360c046724a47950e293c52c88bd11722a345238e611aba206c49b8a2114e532ee46c8cba940723643db8c4a92db25b45018a4b1cd124566ce891491fb35ac47e8d629193286c5164d8b86b6362a595cc6b165632026fac7b71c892c2e5b58b1f1629375e4dc8dd69a0b08046824b2f91b21a3465d4e4f8956099460c4c35849e2e124c0c9851302336a4e6cb5b1ab522fe4898b9e930f261c4c188be94af2dac1ca8a5692cb144c489892116fe2e7c4f789f31339340653c819d1a012a7654e8d4112ca21ec5b58839144e0c045da4a9d90f6235c4b28997161a187c3db88fa92f3283c4b98bc312f22a724aac9cf067e2be426489550802313a64bca4f11b611c46724b25957a38545928e129bb32a2c6ec4d0d9832317e2558b9e99232a446734c93950e273c19f8b89171e283c4b9865d182620e45a64d49939e0cfc5c48d489c0f100c3058e06920b035c4048c669a9335245368b8514862f2c5a048ff91fe2dd41e189051926324247fcba711fe317a5e6c9cf067e2e245c784e917b62dec5e64951941e25cc4e7833f17122e3c2748bdb16f6353c72d4b43948e2a041f68d7292b7273c19f892116fe112c53b8acd1596313c589839b19cd2fee4908b7f04ca07dc5fd4b219586384a623cabf1c2924c6238844b12422dfc71c88f916262a4449886b3188d38e63598e391c32187271cca0f14ba2c9c71c8a930d66154c49781691b220b0c5904e399a8238e44ad865d0d662a4c6438e391686389a4adca0f139e0cfc5c48b8f12e60d8c32e8c1310722d3271cca930d662c1c4908b7f1c722a14639895b125e05a46c8840f15b635b262cc6410a1a24b43598a9302d23644401848e968721ec23888db0d6624bc5a14e19925e3862713c9cf067e2e2463b8e26990f321c4a88c589c332a4c0b48d9097732a4c1808d9091ef363c6e580d711ed274e4e7833f17122afc5618c77148523de0338cf09a9329745078d489bcb344c46d8d8f1b9624cc6f28cf111ee346261dcad918752cc64e98b309993274c6644db193a636c2588cb1117712fd64e98bf498ef274c63b4e6f93a639ba525c9d314952ebe4e98bae953b274c54e4d0993a6342268ec9d31a392d9e4e98b669a8335045dc4de39bc62ee25c7c9d3171d32b64e98cac9817274c6054cdf93a6337a695c9d31a55276e4e989da994b274c652496193a6258266cc9d319b12f2e4e98bca985b274c6164e2796e6389a6c5c9eb1b1533765a08b73179138f64908e3d16fd36266c48cdc95eb18a44b14d498a262e7a723c42316bd376603887c11526321a481c92116fe155427e8bfa94db297450787c7173d264e4c7899319b92ede4e98bb69c4f283c4b98b6b163e2c52606ca5d141e05345cf4ddb95d628b2688cd910c3923564e98a0f12e625b45018a4b1cd12ede4cd89991a1138ae5238e2a939f29745078dcb1741352e3c0811b15ab364c62d48c197322dac58f8b149b3f353c6cf4e5b99c22c525ecc9ed13de24845cf8b7717b2281a6f0cde1177130564e98b8e963b274c4968c1314920f340a2896317ea25be4b2896f15d62c72489ca0b16322ad2488cbab15e62c6455a494193a62f2c7118e6c927f24fc4a48afd97f62dfa477cd6913a625741ec8939151a23bc42c82a1141e363c57e8d3f12e62eac19f892d01b22e243a28b8f143a13a452c8bdb16f63692477c95d09460f6454689c7129e29d45318a83150a23bc47889d30e522504488891311b61d1406c8bab198e36945bd8bdb182a13a2488c911125a396c3478cc311a22c046cb8cbd117a230456a8d4b10f601444e78da5194a2dec5c88bb71c4228da488c9411756331c5ef891109d22f6c5bd8ddd1b4a23546cb88bd197923be4e98a63127225045078d8f15fa2eac19f892d17122e3c2748bdb16f623c45e688ef197e32f42798d9d01b21d146884d2d917a22ec4a0825b03d632f261ecbab17be2bca470c9d30bf60bdc66d8bff130a313466c4cf596922c524e7cbb9127e24e44b98de31636281c1e28dcf052a27ac5658e36982b24445efc93f127227bc58d491193a625045798ab5067e2e245c74da590f62d2458a4cc793b227546a14d839b06331a523ca8d023a046c5eb8a0f0d9a24845bf8d8f148e360c56d8bab176224b46d28d6914c60f6462d88dd122128265048acb13d607dc1e28a250bf61bcc23b8c6d18d60a543748a2716d62e647098e2117bd295e58f89629223274c08e8a0f1b9629745d0833f17122e3c2748bdb16f6363c3c08bcd19e1291e4e9811d141e24846e58a5d17420cfc5c48b8f09d22f6c3c08bf112622dec6c78b7f1a2a2b945d58bb1148e01ac5e6891114ce3352523c11d1242372c3c08bf112622f5c6c78d8302362a3452d8c5a9c3b21ec58a4a09958a2b0c5138b9916d52f36507897311ca2f326c7c9d3141e372c52e8ba1067e2e244b98db1140929764908b7f13de27cc5fd4bcd9692230a47cc9ed17aa2dfa49ec93d1646283c5d0491f9236247c215499d933a36d649e89411b6927fe27689fe990b1d8c1258c849c17247448d8c5e927724ec4e88e0b1242281c6de8ba09443299c5104911922223e261ccad914a230e25e3c8d9178d37c624b8df09c6b2a4c0b48e3496bb2f345ae4c3391da30ca638ca5d18e124de49b8d8e9b13) (q (ReplayFast.packedGroup 6 0x2d72585c973161534ae4de8abd155234ac4b98509137a2de46d389bd157a2b1c55485fb1786002c519896f13f226344f84da79b4e37e44ba888f0f8e39946054d2b85ee37e444787c71a562b1c4f389e3131a2dba695c97305da28cc4cc8ac7195a2e7c69589c51962375c56589a318e232aa4b7cac71346282a519c5551c29282e5e1800b0bf62b2c50582011b11376e4cc899b1bb537d66fa8962947b24b451e496d92e625b25fcc87b13322bac4cd8bf8972f27bc4f98b171625331e4f68b1a9a4b2d1c5c7497392e6283c39488591a4a2a34663892d172e28cc48683ed15022344247868f1ac61d143ab895d198635dc6cc83a2946728cc4b78d25198e2e5c4968db917b22f0c4ea8a3909d225cc5ed8a0f0e522fb419f8b89135a32645248c9b17962e645618e171c9a2c045a58b8492df25bc6928cc7172e24b46dc8bd91a4e2f0c4ea8a3909d225cc5ed8a0f0e52187c6d689ad135e23640a2848f01b22c045818e1706c22e645688da9145134966638a3312e6349451c8c13149225bc46c8bed067e2e2463b8db917b2349c5e189d5141e1ca430f89ad135e24b40a28c55146625cc6928a39182629244b7814511b22fb419f8b8918ee2dcc6dc8bd91a4e283c3948dad163e26b44d783ed19522c746a68b0306c226a43194c559486385c58083cd18aa2c0c56883609b7328cc6928973141e1ca45f6833f17122ddc51c8db9147213a44b98bdb141e1ca442c8b771bc626dc6638b99125a2e5c1f68a810d1e123c6b1850712ba26c26f1ca8d146625cc50788590c3e36b464d8c9912de23646d48de314c629e4663892d028a2e5c61788d1145223bc6b48d8d120e35ba6f1cdad1466326c64c896f1b5225cc507885916ee35ac4a789c3162e310c6f14db998ee304c5248cc7136e25bc4968a43028a0fb41e6848f12a636e44d8cde318862c5a519cac712e62ddc4c589bb14662c6c49c8b171a4a27545f6833f1712283c4d889ab198e30745b98b4118ee2acc5e58b97157637a464e8e3f17fe313c5668aa7195530764d7898b13762f64663897316ee28cc58d8939162e34946938bc313aa28e44d68c9b183a16dc5008ab306c236cc6098b6914fa314c6f78ac30d9e355a60ecc9b198e25cc4c589bb14662c6c5ec8d27141e36b44d689af03e630745338c3f14ea26ec6928bd9178628e44d68a83150e304c6f786cf1aad30fe6708839187e378a60ec9af13762f6469389ad0c662c0c0f9808515a236b458f8c1d1a9a326c6638d25178627545f6833f171225cc5078a39187230b4609828f193a33845ee8c531bde2b0c70b8e4d16022e147188a0d0f2225aa61fc5811bcd33364908859151a24b44a78d6b198606546cc8ccc9b6b36d45bf499d933a2dfa5f7c92117de30fc1da891e97df162c5f7844b19422f3a47cc92111f130964908c24938724844e14e339c662dfa5d8cbb116fd373e4908dce97372e6c5bf49c59242271271dce3b16fd2c6e4908b1a96e32dc45bf4b1396262dfa5bbc92116ed2f565ea8b7e9997248466549a5924233325f8c92117e136ee6dd8b7e982330445bf4a079242281a60ec92112e62ddc4c589bb14662c6c49c8b1717b2349c4d689af1839314e4b98a0f023a0fb46b34a7d97b22f0c6d689ad14fa29ec6708c1b1bdd36ce6d68b1f16e636cc61c828f18a52ace4908cc712e6262c4dd8a331636349456d8ab294672f644d589af1465349649089c117b2349c692897316ee26ac4d789a5014a26e46948c1f13d6392a6dcc92112e62ddc22783111b7132a64b98a0f0c3e23ea4d3cbc1185935f656589eb078a35f261cc973141e216447e8b97924225cc5bb81950df636e25ecc92115b6002c4b98a0f0c3e36b458f8bd9172e27b458d8c39134e378c6638ab316e6326c1ca8c9912de23640a288fb1b652ace4b98a0f10b22fb419f8b89147213a45ac8c7714f206546b549a7924225cc5ec800b172e30e44d38c2d193a1d8c55989ed163627545f6833f141e26c44d58ac7134632a453b8acd189e1b146f38cc6934f24844b989ed16362b6c50789c3134e299c5e04c39924227544b989c5188d269e4b98a0f10b235aa559c92112e62b6c507885914ea2acc4e18d6a956727545628abf14ea2acc5588adb12e6283c0e98bed067e2e246d68b1f147231dc6168c1316e632745b48c9b19c236cc4d3846d187231046278af9101230d46404b97924227545cb8abf12e62b6c5ec8b77162e29d456189d919622b145398de3138e0a7c0798997134a356463489bb13aa2b1455f8bed067e2e244b98a0f1b5a2c7c51c89ad135e31dc6098b731ba62da46d985450ac211b46228ad1134210c40f949c792e6283c42c8a3909d2271c5228b59148529ce4ea8acb03ee269c4f58d7c972f27544ec8cb115962b244d889ab134632a2505c4fd1372356a522c92112e6283c42c89c3094635b25ecc21913aa26c44d589d9157637a46588ac91596268c6544de993aa16dc6f4493b950a35aa62ec54518ba1b9463349d5924225cc50389d5198e24ec5ec8a44927724844b98a07198e1d9c4b98a0f0e5224b424788a11be536ce4cb8d4c95eb21ec45e89cf17da32dc5278af5172233ac4cb8db295eb2d2457a8dc69b7b2dfc6de893b14162ad26b7c7b11add329e55489bd194d24d670d8935172d24de4908c3e96cb26dc5b24b7f9242) (ReplayFast.packedGroup 6 0x2fec6be493f882627fa548c973152224fc4828a0f17561d9c52b892d139e0cfc5c48b8f09d22f6c5bd8d4f19322f3452e8e531a2a237c5358a8d14c234442a7880300d233bc69c8c8718e62be4582883712b2255c5cf8d9117722b9c450866b115221ec4a08c231616389c64e8b851ae62dcc4dc8b5b17ba313c5cc8b590f7211143b284690a922b3c6068abd1902083c4db876307ce0c845e18d271a0625145a78c8b189a25dc5b34c81990231d455883a116c23932688ce5311be29845358a91120a283c5d58767125a123c34788a112ae34446394e53920a283c5d58767125a13cc24788a11ca5237e4b98a5b152224fc4f58ac9120a283c5d5876714ae24b44e7833f17122e3c2748bdb16f6353c64c8d8f1a2e36645f88d1b10f6250446f88d90e8a2c2c5c28bf91b4a123c5b989bb00d234e46ec8a75151229fc5428b9916b2389c5548c0d1c42083c10088e09bb32a444828a0f17561d9c52e8b2711fa389c0ac82271a8237644a84a91920a283c5d58767125a112c47c8b131522387422588f9162624145078bab0ece24b434888a11922200c2474e1d9c3a334c5478d8f1b32283c5d5892d00d6296c68d4cd39b36334a70ec44b11f22c4c5488905141e2eac3b3892d09e633540c6848e97e3236c52c8a0f175624b46c78d991a35376e4b989cf067e2e245c784e917b62dec6a78c991bb524165078bab0896241252bca5714ba283c5938bf11c7219746a049058a1a17144824a5792e629745078b2717e238e46a08bab1762273c19f8b8918ee2dcc52b8973141e2eac5f88bb1139e0cfc5c48c7716e62fd470e847111b6274c5348d3b179201345aa49d392e6283c5d58bf11762273c19f8b8918ee2dcc5fa8e1d08e2236c52c8b6b14ba2c9c71c8d41125a363c6c18d3b149e20e45134e39941e2eac225844f0622241647c8b129bf329b45658df91b1617ea523c973139e0cfc5c48b8f09d22f6c5cc8b6b163e02944b14d3582c622144034bf1941e2eac32080ff125a372c247854f10062fc44b98a0f175624b407f8641091e34d44018a47120a273c19f8b89171e13a45ed8a5d164e112c49f8e391822274c5048c9711ee21ec6a088c11c4e35f44de8a6d12f128264b98a47089638e46088a0f175624b407f8641091e34d449f8949139e0cfc5c48b8f09d22f6c52e8b27141225cc2258e391822283c5d5892d01fe1904247890b139e0cfc5c48b8f09d22f6c69f8a6d17322dac61d8a269a7f112c71c8c11141e2eac49680ff0c82123c4858abf127e27ac69f826d1b1e153c4828bcd1b962b6c71b88f119e128266a08a0914da290c32e8c7697e32fc454b8ce70d22364269ac97300d234d45eb8d8f0a9e364c4018a0f1756190407f892d139e0cfc5c48b8f09d22f6c5bd8d4f19322f34486892b16ba35cc5308d7518b6233c2a88a3491ef34fc136854f179a363c6e5880911e223dc62e8cbe9c6f2b2c2a28c5d16ea2be457d8e36948f25cc5078bab0c8203fc49689cf067e2e245c784e917b629745938dcb08962b94546848f0a9e200c2798d3f148e345c56a8c59141e2eac49680ff0c82123c70c880298b330445368c591a2e363c6c98a0f17562a344968bcd1b96298c5078bab125a237428f8d1b14de339a531ccbf11fa299c5318e0298b32c4c66589ed11de31644b989cf067e2e245c784e917b62dec64b87411b4931664858a091a81380e7018ce6920b283c5d5864101fe24b452e8b27179a363c6e5844b161224146a08bfb1822316447c8b131c7a2a14247880309e634fc6488d170a3e23f465f4e3d889629745078b27120a35045fd8c111756316447c8b1315222a3c71e8b09125a363c713887b14b224c46688de50a9e380c4014de592e6273c19f8a5d141e2c9c4828d411c7a2eac5848b8918ee2dcc07f8a3d14ad24165848a0f1756190407f892d0896241471c8c111206242c24749059612112c47c8b130b02283c5d5892d120a200c54b8ce6920b283c5d5864101fe24b4247490b92e6283c5d58641139e0cfc5c48b8f179a363c6e5854f09e634fc6898d1704da291c485883d19e215144828de504b623ba6f2cc1317ea389c5a6887b051e2d544b1490b92e634fc13684f31a2e283c5d58641139e0cfc5c48b8f09d22f6c5bd890b12e6363c2a78d9309e6200c5078bab125a273c19f8b89171e2f3452c88db08e2316c6f28a8d182631dc6168bf51c4e290c5f48962921721ec713890b19e9291e5078bab125621ec5a18e26925701a45eb84f3141e2eac46d84711256299468c4ad592e6283c5d5864101fe24b44e7833f17122e3c2748bdb1b1e230443d8a5911b6123c2a78ad5100527fe4c589fe9c87390c5234d7b8922228446d8a591b1e046c6bd8d4a9c8f14247234d0f925a1edc34688db14b2363c6e588fb0b6a184c43c804d1862364c6878921186d343e68789cb1a6234dc1368c5b091e29a4530876701fe339434888fe97d325cc28489b7131a21ec4e7833f1712297450786a1051e079c5a68cc9170a11c41ba8c9710120b0c5f480ff175538ee12d8bcd1b1e372c71d88cd100a124447888d319e215141ec8b7516a235a2466ce3b151a236c52c8d8f143a35a41ec88f11989234e08a80e716ea257c6b44cc591b629645e68d8f1b9633c465f8d9d198928fe6068a5d141e2f0c7098b9e9847308c51f88d3119a))) (q (ReplayFast.packedGroup 6 0x249653589251962330c5468d2b185932c6507800b121e366466d89eb1962252451989a7134929ae507892f0a0e247c52d8be114d62a5c5df4ae99586384c67c85fa977f283c5fd85071986123c6cc844f134933e64b9899b1332336248fcd49123d2e7e5cf8a5712e627445938af90c160a5467c8bbf1796388c5a68e6d149e33a45438c1719b92e7e2fc8e4f13a22e7c0fb8cb0973f17e472789d1173d36be50789290bde36ba657cacb03ee31aa54dc0ff17552e7e6be8cb0966f21ec5858bdb17312efe4b98bbf141e25cc1808b37173e289c5c78b8516d613a46ca8bdb17312efe5df833f156a2ebc5a388a915352efe507887b161632745c48c4f171e2e146f684e90ae62f6c5cc4b37941e0c047188b9f170933e667c8ac31c262cdc00982950c162be44e88b2710f626dc1808bab173e2fac5e58c5f1316079c5df4cf992e617e43ee8ac31c2617ec70f8c6d03a227445658cb102c60bdc67c86e916c21ee46578ae90ee22ccc3d9898713323362636cac31552274463684ab0d4e27e45648d889c3f25cc4c7899b19b12a6e5c48b4715360cfc5288e1f15692e7e5a38a551535317e4b98a0f1c462d345da896297d7283c6a48c9d170a23d46248c4f17420cfa54dca6d17122d1c19f8a9b156a246c5f54a5d93162efe35082a5177d235617c8a0e97f71ca45074d8f8fde283a536c243141d35261da8a0e982321645074a91823a283a52bc1d3141d273e30f8a0f8896283c4e7833f17122eac4968a57152230446a48a6d1b1e2fec46a8d8f08962a446088d4914da2974507840318be2f0c5908b9e91ab2e1446a8dfb1786241462f865d1626381c6168a8f15320e6c5d88bf119a92fee4b9844b152230446c78bfb1a9229b452b89cf067e2e2452e8a0f12822e142018afd12e6273c19f8b8914ae25045c28d8f08962a446088d49158628fc4824afd95fa34342258a91182235245368ac314ba283c5e18e13173d34362fc8d0c98bf112c5488c111b1e2fec6a48a6d14ba283c2fc89051832317c57e4d8f92e6112c5488c111a922b0c52b8a0f175624b44e7833f17122e3c2748bdb16f6353c64c8a5d164e363c6e58d410a0e38e468b8bf91a2e29745078b271a822eac4968ddb1a1e2f54662891917e12f5646d8d1714ba283c5938d411c722eac283844b152230446a48a6d158624b46c78dcb0c0a13cc2c48bd5134a0364589804715da2e7c180842b107a331468789911c2625cc2fd8d49139e0cfc5c48b8f161626dc5b98b4108962a446088ac315522b244f689eb143a26046098a0b19b1376e6a48a57139e0cfc5c4899111aa376c2d08b8497f321ec4a08c9d170a16844318bf912a223643ce8c4b0b6a184c43c8c311a26364c4ad826d17aa26944aa8a2b16fd25564aa8e27147e240c5cf85f9145d26464b98d4914ae273c19f8b890846079c5c28a4b12c5345e4b98a5d141e2c9c6a08e391756141c6a4892d139e0cfc5c48b8f1b1e112c68b88db13222c4c47c8e3b14ba283c5938d411a2e236c5f88a690602346271dc60509e6162406c804715da0c04215883d198a343c71d8d5b1c4e304c6168bf517d2258a4c8cd171c722a3c5f88bd49a2f25cc2258a91182235245368ac3155221ec4db8d530bf62f0c0058d1712e635244e7833f171221ec52e8a0f14ae25045c2844b152230445368ac3136e354c2fd8b9f0f722f0c2fc86ef05ee2de42c1899119b226144c1836103e628044f08afd1596320a68bc9511a2e2b244f58acb1302264c66c4d179c72112c5488c111a922b0c57e8b1314662f547138d17026627224c8c98f132231fa6adc44b152230446a48d2b08962a446088d49158626f44818a6d1aa62f0c0058d5b13822aa452b89cf067e2e2446a8ddb170a262c59c8c470f7a303a505c98f141533166628a8d12e6112c5488c111a92283c5d5892d139e0cfc5c48b8f09d22f6c5bd8cc519ea2f245478b73162631dc4db89031bf135265078bab125a29745938d8f1a920fb468d8d4916b6283c5d58d4907da24344968d8f0896236c5e68d4b11f2254c5078bab07da2f5c5238c9297af359c5eb8d7b00d230826a5cb13151e352c6b38d7514ca29ec6ae4bcd941e2eac6a483ed179a29ac5308d871a2a359a6c3ca0f17560fb449684f3091e22846c34bcd941e2eac6a483ed125a2fc4279848f1142236c5078bab1a920fb44968c2a96b725cc523887b1c4e273c19f8b8914ae25045c28b0b16e62e3c2748bdb16b62dec6a78c991b1e2f345ae8a0f1756056456d8bf911b205146258c271ac92d6e2258a911822100c55f89b917f6273c19f8b89171e13a452e8a0f16b62d6460388a5171637445cf4d1b9a82141c71c848f0a9e01a42798d9317ae346c5308d669a37283c5d5892d121a0fb45f88d1b10f623646b98b431bb62a1c713822712a1291e5078b43175523063ab895d1aed35264b9844b1522304452b8a0f1756273c19f8b89171e13a45ed8a5d164e35244608a4310f62d045e58c9d170a291c5468bb117e228744f68b13166a313c12784c917aa35043c1897b173e02c42558163110a09fc6974a4792e6273c19f8b8914862e3c2748bdb1732230443d8a0f175629745938c77148e2f24687865d1a812f565078bab125a160454b8cd4943b296446d8a0f175624b46c78a8d143a2ec45ea8adb11dd24162258a911822) (q (ReplayFast.packedGroup 6 0x2ad46328b969193266c4cc88c892d319744b44d739b4235cc5c849699c362c3c4888969189221ec4748ab711d6266c4cc8a2d14362b6c5014969961e24444b48b0f15ba24426aecb9909d22f6a630c311172d25a648d891d15a6056456d89691c3620242248c609b6b155427e8db49b0b37b45a34add9c9e03fc6324e4f956a190449680ff12a62e5a632ca9718c92efe5878bbf12212ff64b084e894ab29545fe4cb389d22f6c5bd4bfd87362ff2657cbc30bf22d845878caf1966393c45f4de78b02379a53dc30117c135d6587814d117d2a464a78b9699d7108c5c28b89067e2c3c43d896109d22f6c5bd87991a9e22f446d8cb7149e33ac6e38beb1221260e43d8d4f0f3222f465b8a65149e33ac5d18dc69b132b245548ac3159636224c2c98513060d82604cacd1811383e4978b0f117e2dec5e189111c1e2c3c4888b7b17b613a45c783ed1bda2d1c4978b0f117e38ac6e08a911aea38446de8a6714ea299453d8add13722b344b284c91b0a28dc6ae88a104021a9c43d8c2119062c0c6814e0f972226dc3dc814d1c1e385c7088dbd1be61d9c07088a11c8534060ca86fb172d30466088d009beb273c6fa4bfb97f628f2610cbfb184131766c78c5c9277304449d4ccd999a283a47ecc1111f929066088a40993b327462780dd0df23982627cc4f067e2e544448e1a9977273c65d4a919522359a501c9cf14052e365c68c9c976f25cc5db49d793ae283a67ac97319e92f264b98bc89b4b25cc6d24d5195223542477cc1111dd382e6c78e0a9bbb377450748d191a2283a6cfc9731b3d38fe71f8a0e9bab37545074a6d94da2f1254aca6d152936566ca8a0e97c32f845074c5798ae283a6f6cded141d38d671a8a0e9be737cc50748f591ea283a6e0ca911b812cc64b98b30975b25cc5d64c6598ca283a5d1cc11139e2e8a717ce2f141d39467288a0e9cc730447314b3b95222cea6a3cd4712d92f1e4e78bc6975f25cc5d74b45939e2d12499c9cf12652ed65da8a0e969325cc5a44e73939e39ca6e4cdc9141d259e52b896695432a845074e319c62283a647c9cf191d39164e78e4497832f045074b239646283a68ec9731a3932de65b8a0e9bd737ac5074d859b0a283a6f8cdf1141d379e6f38a0e9b87313c64e494f9822253a6d0c9731b412c364b98b0c9187230c6e14cad92e632b266fc97319bd276e4b989da994b25cc6524bdd97ba32725c2cb8512d933664b98cd8975325cc5d44d4992e62daa6a7c9731a9d371e4b98dc69b8b35246e24c1794ae305a667cccf141d23ee4e788fa98a32a446284c499a9231225feca6d17f935d65488d749ae72a446b94b3f98222cfa6b6cc111ad935ae6088d6a9ad330446b44c8d939e323246aca911acd322652b8c889ac730446b14d6198223582639c8d518e5319e6c78c6698c7295c6314c619b1e3182736cbfb01b1390e5fd848e974f363c5d34b759b1e2dd2684cbfb0e8531365fd868e96ab273c5aa4c8b8b3a322a619ccbd186530263e38b211586182c604491f8602236c48f4d0392e617e40038d271a062d3c6268d08954b122c552495397f6123c4a983cc9797304c6744c2d92e6144c2e489da965f273c5974c9d993a25b262fc9c30d2e2eaa4b6cc1112da2b8c62f8c2d1796390c56d8d609bff283c5468dfe92db25b44878adb1cda2f2c61688db18be390c52c8395141e30445468cc3129e35ac4a5892d172e2eac4e18d40972f2e5c4928b2695e72bcc4f98c3c92db317c6168e6d179625b4563897316822dcc5e48d3d051e2d32721c97315060a3c5a64a1f9822287a69eca4f1a7a390c6744c2d985a029462f4c3d975630f458b8b7698bf317c6bc89731cda292c4b18adb179633746088973139e283c56d8e6d1496258c46b8bcb12da296445d8c5f16fa2aa44db8a190bf6265c5638839131a27c472a8973139e39b44b68c5f14322f2c525896311ae2b6c2fd8997158e2aa44db898d13e220e45b48c01145232ec0a28af31a812da64e78c1112e6283c5368a8514ca299c736896d18be28645e18a591796292c4b188d715b639cc2fd8b6915f22b1c55489b7131a27c441c8ac1151a22ec56c8b7d1ad2388c2c1811117762d045b98bc915c232c44e78a6d1b1e12444028a29126a24246304cb19986243c6588cdb1a8224d44f58b27129a2c6a72acd611802333465d8af31a8133766748e5519b935e62bf8c2c96d325b462f8a1917861bbc3cc8ac115b6265c4b98c11179625b45518c7f0b3a2da453c8d791ac1388e6088d611ad22a145b88d4105a6125c6dd4c5f9cda2f2c1808c5e9cdb39b44b98bcb1c452dc65038b71140e251c5198e3296e32dc44f78b26997b25cc4748b489bef25cc5e48b73168213a46098bdb199325cc5e48b0f16f62e645a4850912c6262c35081e719922c3c4888a0f12e621ec180892f12462a3446d8a59117a22ec5878df3198636f46cb8df7197a17ec5e18b1919be39bc5744b0f93de27cc4ce4bef941e24bc584899d13e609944888e1b0a0e2fbc54b8b0e977f37cc50749a79822109c49d4a3393e62c9a5f5c9cf028a23ea492cb77198f331c58b4ae9941e27444978b27173e35044db8ac31c262eac2838ae910f6236c180891f117617ec5548a5b0bf22b1c4c6892517f6274449788db0602247c5d0833f17122e145f580ff159a2a9c2478b0918d9) (ReplayFast.packedGroup 6 0x10fc0b18b25114a0bb458089dd1aea2db44888bd114762e144b08929171213a45ac8a7f0cba386c3a78c730cae2e5435f8a110ace390a67fc4690eca33fa657c403195d23ee464814511b223ec67a4c19961e22fc60c8c6b09562b2c4ce4a1f99c6391c6ab4b09968e24dc71fc1951c7d2efe5df8e1b161e24445848a1f1bed2efe5df81f704ca26724e2cbbf138a36d45d04a1f98762c3c48883ed16022c246678507117e24b45df8b411b5e39b45818a1f123a30ec5868a1f16122c3c4888507125a39b449383ed1602333c45f8bbf168236bc46d89d717de2ad427e8b9718ee304c7088047142225845cc844514da2b0c70985fb16c20e845de8cf8923b21ec48e8ba1156a24dc4e28b97159227ac63b8c1316a6011c5088961166e1d945548ac31c261ee44db85fb05ee33fc4c086a719b2263c6c44a1f96122c3c488892d07da2c046678a5b151a234450f88db13ae37fc55a8b9711de365c6964a1f96122c3c4888507125a39b458188bf177e36bc48e8ab5172e25740238a1f167e29d453c8da516f62e445ed8a371c261ee427486a705ee33fc5c789610eca284248ecb0f1222141c584891d12362b6c5ba4bfd91762e2419f8daf17fa22f245dc8bd171e13a245ec8e517b62dea472c8e5117a36926d8cdb109d228145c4833f1b5e25825fbcbf7117621ec4638cd89b63239c5ed8b7a940b28144b98db091cf22ec47349d791b62efc5878911060237145f7850703ee386a5d9c96500262ecc5368c7c977f2c3c4888dbd0ece2c244968bbf1142390a520c92d14823194626818d12ba275c5cb4ca39946258a6fbc92d0a0e390a49ec93d19e9257e61d8dbd168213a46098bdb150a269c6648d6d07b2257c5ba883d1bee33d2664c25b03d6332467a4daf961e24446d7892f12d2384407f892d0c82254c7218195172e2ad46248d731b422a045c8492f9b5e2f6c2748b8f161e22fc4b4892f1c22244407f864111ea2d1c7218b0918be038470d8c091b79319649680e11c8536be4978b7b1b5e368455a8b0f122203fc6328cb7172d36be58789111b5e29c45504d579a9e396a473c8e71b49277e3058cae9aa7354c4ef8d56996f03fc32089529a932e3c2748bdb16f6353a58fc9b9157a1ee47264c3b96e62c365868c3b163d29560078a5496172d1c5c24b1f963e2c2c43d8d49144e2ed4585830110f52c7e6a48b1f12c60294586493d81ae24f25e4cd411be62dc2586cd49161621ec5868a27149e236c5e48cb698c3113c6304bc996160c0443d4b0d851e2c32535c3ed14d52c365868b89067e20e470d8d49163e37d45e44ccf925e2a5c2c08cce927b2c3c49e8071172e1f0462e4a6d97120cfc57c8403099229b2507ca9314f52c365868d49141e289c5f58d491b562c345078a27163e2c2c43d898b12c60c045da4beb97d62e12507cd49163e0a3c4b18b0b153a283a5f5cb0b1c6221ea4c5c6a113152c366d58b0b10f63524586828f0d42262c5138e3117092c365858997161a21ec46d8d49163e258c5f58af2931714244c589bf155e24fe0f38509136e24fc55488ad13e22cc26d5c9971b5633dc46b8d49163e27fc4b18b0d171e2a2446b8dab161a352458f89ff107224cc6fa8b10926736ac5868d49163e27fc4b18b0b12662e142c18ac5025e318c5518b8f09d2290c63b83cb18222d145ac859d05962e92544cb71151224ec609828119d133de41c8cf691af36ac5858b0d1a922c7c4ff896310f624cc5c2812f191e318c5518b8f09d2235c5218c77079630445a28b59157216741658839118a27fc5868b8f11aa27a46a048c599ee2dc42c18ba598fe1bbc1628ba5118a248c63e8bdd04fe0cfc58789da99ef27a46a04c639a922c7c4ff8963161a318c6d58b0d13fe2c045c78cf71a922c7c4ff8dab161a144c41c8df51bc133de41c89e91a8223545b84c6392662e1246bcb0b10f6352458f896311ae24bc61548d59512352458f896311aa24ee1e5893b129e00845cb49e99a922c7c4ff8df5161926d62ce858318fd235660988d519d12aae55589e9136933365d58a0715e635045918a9500c6370a5d0cb0f174127fe1478daa98f3317c6a08d0115e52c8e5798bab1a82281c5918b1a9b572c346a48b8f09d22c2c43d8a59117636ac5138c79149e27fc5218c7715061d044dd88db1c621a846668b85127e17cc5bc8c6313fe2e3c63c8d49163e289c5868a4318ee26ec585887b1c622e1449f818700262ecc2f98cf716f222b43a088bb150636ac52c88db199a1a8457c8d59161624fc0c38013176617cc5bc88ad0d4221ec7188dab0596347c7328c2d049e32746a38af3156935666ac8b0b09da1a8467e8b0b12fe2b5c43d88c3156e2be446d8e311baa2e145738ca291872c2c43d8a4f171e13a45218c7716b21d044b34d599ab2230c29d8ca30d6230b2631cc6308da1c745ac82cb1a3e39944888b8c9ab327cc6ac89e4985b2be42098b0b09da36ac63d8c2d179527fe5c78c79161621ec6a48a27149e2c345438c17161621ec7188b85161613b4209887b11b62be45438a4f137627fc0098bb31b912f2e5798bab156a281c0c98b8c98f335245138b0d163e2c2c43d896318f239445e54ca3937613b42098ca3127d2ade5278a8719112a265448a85179529b670d8a6d168d25a6587891112d22adc49c8e4e956f2c3c488896901fe)))) (q (q (ReplayFast.packedGroup 6 0x2cb448883ed1aa22a1c6ab8aa51b092ff65878a751aa224426d8cb0f1aa22442585cb0d155a36bc57c82950dd2100c5858db117fa2e144b08b8909d22e545ed8b7b1732353c64c8d9f1b5e37ac5854d9f9b3e2d745438a510bd23222585c60b08062c2a680cb0f12222c345568daf1a022c044b2896109d22f6c7158b989a0324b45468d01189a27e455683ed1722340452d892711ca36945868d0107da27e452d892711ca2e844898daf1c4213a44b08aad17222e4c2018ab517322e3c4968bbf14ea29e45418c19146e367c23b81730b821a9c5968cff154a28445a387571c7e39b40238b969b4b23f46d24c4d989a390c3a288a10eae296c6ee8be111a2363453380b31ac625746bb48e5955a2e4447288e711b637fc6c98d9d14a6236c47e8a651971294e65f8a5319712e4e55a88e511ce24b45468e1b14b6379c5cb88ef172607ac6d28cbf11b624524fccaad07da2e446d78e2109d225845c789f9155a2e446d088db197a30cc4748b0f117e09fc1808dc5028a2bd44b18bb3137629724fcce1b0a0e249c4fc4d01955a340455a8d7307da0c2c5c8892713f135ce6808ab5155a35cc5338a81172229ec6d04d739b5e3884274896118be386c2018d01156a35cc5028b89067e23b455a4d73971e24b45568a8d161e35cc52c88db1b0634cc6288aad1ae622e47158d5e98a331445c88c33197a22fc13f8ded06022d1c6e2824f028a328a710cb0d155a2f6c5cc83ed1c5523064968c4d1c8623046b14aad98762d046d78b0f155a388447d8b8512c213a46098bdb16f624445df8ceb136e30cc5d08e1718762c3c4888aad168236bc47d8961182613a45ed8b7b19d630cc55a8d011602251c5208dbc9c2f244c3dc8e1718762c3c4888aad168236bc47d8961182613a45ed8b7b19d630cc55a8d010ece290270bcdbd1c2e30245e18b0899d730ec43d8b0f12222ab45a08daf11f625846098b851c422efc18088bf1be633ac37a8dbd1586251c6aa8bc313be35f45cf8b471c7e2c6a584cd7d161123ee587891111f632bc6de876718ca22846f948fb98762ab44db8c7711f632bc6de8e210f0635d458788bf0f722d7c5b083a112221d9c6f98ded15ce2d1c19b8c7a91f7108c47d8cf90bf523ee58788bf161e23ec3b18911187632bc6de8d751c422ab43b38df31bda2b9c4508c6518ee2d1c709833709162ac467648fb8b42108c5878e0f11f62442657ccaf16412a4e2468cf4964335d45878b21117d32be6ba8e21158632ba710cc3b1c362ab45a08daf161e38845808d75128e2a4a710cbbf1c362ab45878e21178617e44d3891117ee2e3c56f8e1116f62a5c5cd8c611586306455a8a6d1b412a5e5568adf1c222dec5fb8b8f161e2efc71089a71222386c4db8a97178617e417b8b790bf62cb466788bf0f72342458788bf171e2efc3b389271b7a27e45618c19126e29b4565887b1c3e31b2684cd091bda2c0c5a38985049e2a9c66c8ac30992306266ccdbd141e21ec6d08cd9126e26542a48e289c172e5c06b8c5c95bf2fdc5c78b0f177e38844d389111c362a5c5e185f90bf62b7c6fb8ccf0ece22fc6de8ac318322be45368e0b10f6387c49b8acb18d92fde61d8b0f1c42244470d8a970bf62fdc5568b4109d2304c5ed8adf16f627ac6fb8a5b199e236421389271bfe23bc4fc8d9d1995269e61d8e1b155a2d046d7896118262b7c4f58427187636bc4b084e917b62dec5568b4118262e1470d8e21152e2f0c2fc8bbf13d6269c65d8d691ad636f44838a75150630646e38af9022237345d34adf98be386a4f5c9eb187613a45ed8b7b155a2d046098e1b136e2a5c56f8b0f15a633244888c5f1bce37dc4778927172e27e455a49eb89d22f6c5bd8aad1c3626dc7108a970bf62efc56f8963197a2e8455a8ccf16362e5c1ad89eb144a257a710cc3b136e386c5568adf168236bc71088c915a6300c4b7896109d2304c5ed8b5916f6332453c8c33174233d44e189c0919338844db8e1b155a36bc4648b7b17b6384451b84e912c2338c5e38b0f164222fa5e3cdbd178e258c5c08a7907a635aa464cc3b1c4226dc70d8aad168236bc46489b71c36391c50f8c3317422ad449e8dbd1642244a464c96109d2304c5ac8a79119221ec28488db16be0c044c148c99a9e326447288c91866109c6f88a91156927060ce8d6c92df26dc58785a116be1ee445f49f99b8a236c6d04a93922225846de850718ca304a54bcb0f0a0e24426f3ca971bcd23ee4728d4f193223ea556caad128e2af45548b0f1526271458785fb1786002c623896f13f12a4e59088be928f2c3c3e388be955b2c3c6de89110ece2ab4507887a955b36f458789110ece283c55689eb128e2c3c45f8dbd15262af44de89c513822aa46f98bfb1aea2c7c68285fb130233644c98acf175e22a45a34baf98761d9c5c78baf09d22ad45ac8b9714fe20dc2868c7297f736f46f98767161e22fc3dc8aad13d6251c54989bd138a2b946d78bfd170a25842748bdb16f6353c6198c99156a2e5c2868bfb1bda22844648b471a12152456789571afe31cc5b08be5183613a45f68a7514fe2a2c5138b4d16d6304c4e68b72955b2ab44ce8b0f117e2af44de89c513822aa43dc8e15087e058c00585eb1786349c4c98d53169e33644ba8d34955b30ec4ce8b0f117e36f45498abd138a36bc55687b91c2a) (q (ReplayFast.packedGroup 5 0x399e43d88db125a0c0473349f393e6144c55f887b1bd6370c3fe8aa7049e13245668b2a93e727cc43d88db125a0c041f68c2a95572aac6a18b15157a33e42fd89b71a3a2c7c54f8d529a3b26644cd8d1d194a2edc4de89e7124632b254fccf9106202942bf8a9e962b2fd458a4aab9876265c43d8b8f09d22aac2bf89b9170a38c45138ba910f626e45c280a5171e13a45d6857f1c6233844b18d2b16aa38d45038baa97532ea45ed8b7a93732b1c2bf898d014a34ac55489b910f62e3c2748423170617ec5e18b6113e20e8432e8cdf029a09fc63e8af91a022ed45ed8b7a976b2e3c2748bad176a323c5278b711516305a5b8cb711a82379c5cd80d718ba36ea647cce112c605146478bc917362cbc346890918cd2ed65a48dc712c60c045da4cdf9246337a680cbab15e634045918a071a822a546e18aa7049e2b3c6424aab971e13a45ed8b0c937b2b1c4c689bd1556329c4f18cac9b1b00840a58cc7998e2dda486ca81121a37fc6c680b307da23025aeca8316ba35aa736c92d1bfe19044878e6d16060d824a7cb77129e2a6c6b54b5d8e8233d254dc195198d262e4c58a9b1709375646d8dd496772e3c27488d917b62dec59d8dd516ba232c5498c8c9bab0c046ea4b8997123522680cd01199930565c48c1497eb2e244b98bf498772e2463b8c3a9b3b28146ce4d99940a36626c6ca051b19370e6808dc2943722ec50d4b8f97122e3a586cb9916192e165c48b8496bb281445d8b5c96b32d6461d4cbf940a22ec65f4d4397122c345c784e917b62e624f9cbab13e6350a6f0cde11a8227445934d5797122e3c2748d5717b62dea4f9cb7713e62f7c58b48bb971222ea502ca0517132e24680c33f1a0236f45568b0f1222283c55a8c331b822e4255acab5161e24446808dbd0ece2e5c4968e43114237ca507c87b1a0236f458789110ece283a5cbcd011b7a17142868b969a032c3c6808daf1c222c2c70d8c61122136be58789111b5e27144b084e917b62c2c70d8c61961a2ab45cc83ed16f6141c4968df718c22ad448f8da0938b2c3c48889c509922ab44738b7b17222f6c1f684e91bda3492473cb0d1616386c6f3858315f22ab44738e0b10f6236c1808a6d14d62e3c6ae4e0b9aae30cc55a8cf518c2382a4e2cabf138a259460c800717ca11dc623899d1596362a585cb0d1a022ab45858b990cba3842585cb0f12222c2c18083ed1252236c6154b0b987621ec5858d01168236bc5878c1310f62e8455f89c51616259460c85f91c1e21ec6d88a870faa355a5d0cdaf12c213a45ed8b7b1b622a1c3ea8d569827304c7088c7712c22dec4b28da11742373c5fe8c1908ee) (ReplayFast.packedGroup 4 0x2b044db8cf90bf628b45c48bdb19322dec5758cf518222d641078e4d170a08347224cb3971e32cc67a4c159332305450d84e9175a326250cc8391bc13946728887b171e13a45ed8b0d136e142450c8ac110720bdc5e18bff155230ec43d8b8f09d22f6c6fb8e51161a28645e186ef10721e645608b7b154639cc4b18b4918f223f45428a79140e2d642ce8c7f15b62be408888ef1b8629546634aa9970a2aa44788a8d18f22c64377887b11b6263461d8b77171e13a447e8d61150a29e457183d9140e2d6458b80f11915263665f8d9d1bb92aa661d8ac71552263446d8a591bc22eac2838c5f1bfe243c6cc8c0f0602333c4a48dc5134937de72888391bc231e45d580ff1bed39ce43d8adb1ce5358661d812f15462e3c2748d609b1b36345034c7998f230ea6b0cd61150a29e450389b516b1358661d8adb1ac1394661d887b171e13a45d68bdb16f62c347288c3b15ca265c43d8b8f09d22f6c5bd8deb1b8638bc7188a4f12c62e145a484230e82259c5ac8b650bf62f0c5b08cd7165a03cc1d08e0d18d139466708dc71ca2258a546ca8d18752b965728c3b98762c542bf8c3b162a02945558b8919312aae4cd8999187628b45558d5716762baa61dcc3b155621ec7338d951709399e7338c571cce2c1c61289f298af21ec62b8a071755))) (q (ReplayFast.packedGroup 3 0x2e8c4b14a819ca22a0461d4e519ca2355c7288b8f09d22b1c1478e50958f2b1c5ed8b0c9aaf30ec1478d57150632cc3a0839516ba253c63c8af31ada35041ec8ccf198d2d7661d828f1aae0e545c784e917b62dec6f08c5f16b92b1e563887b171e13a45ed8b7b131224b449f8395170a38c46e38c3b18f221ec46d850914b21a844dd8a7511fa2cf453382f715b62de44778e6d198e2bcc5e08d4094eb30ec53a8ac31b1a23f2496cac71876262449f8395170a37841ba8bab18be24b44c58e429ca339446a1899b18762e3c2748999145a2e2460a8bdb1cb62dec5418cf51c8a1d145d149999336266461d8b8f09d2) (q (ReplayFast.packedGroup 2 0x394458c8b8f11fa32fc6ce88db1bb92e3e63c8395150230ec63c887b171e13a45ed8b7b175a236c41c8dd49ca3394461d887b1756371c46d890c9b8f30ec6e38c5f072a37826e3cc3b1ca221ec5c784e917b62dec6e38e631876317c50c4e6395b6398a6e3ca811876236c5c784e9175a37566ea8dc719c2) (ReplayFast.packedGroup 1 0xcb311fa31e41ca8cb3145a236461d8a81174532ce4788cb2945b305451648fd98762a0447e4a2d91e2266c51648f1950230ec4788a8d10f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5000000002000040080022000000000000460000020040401400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5000000002000040080022000000000000460000020040401400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j16.mpr trivial)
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
  exact peel_all [8,34,46,48,58,66,77,101,102,106,157,161,175,186,205,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b24,b29,b33,b38,b50,b51,b53,b78,b80,b87,b93,b102,b120,b121]) rfl
