import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 138005018534011)) (leaf 906244044492244896076461097006)) (.fork (leaf 113811198697607) (leaf 97318524526737))) (.fork (.fork (leaf 35737953542185) (leaf 136904835915977)) (.fork (leaf 4506001) (leaf 123709085573325)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 1105924)) (leaf 119309428007063)) (.fork (leaf 53823291506) (leaf 688339999733882083300511727622))) (.fork (.fork (leaf 95111044505613) (leaf 136903761928345)) (.fork (leaf 4506061) (leaf 55630449))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 22541666164741)) (leaf 58383297)) (.fork (leaf 95115071037453) (leaf 5014111))) (.fork (.fork (leaf 4407727) (leaf 18143888220177)) (.fork (leaf 80814775779332) (leaf 50064736314)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 140204577906811)) (leaf 46440415236)) (.fork (leaf 76425118900227) (leaf 42951385169))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 931005867666333557036501631032)) (.fork (leaf 35736342749201) (leaf 140200686117047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 106115557138605)) (leaf 454248047345)) (.fork (leaf 575) (leaf 4260119))) (.fork (.fork (leaf 105015642808487) (leaf 48185458718)) (.fork (leaf 1059748007188411278803332268172) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 1030033818471898054197563752480)) (leaf 455590388467)) (.fork (leaf 123709085556881) (leaf 85218258280459))) (.fork (.fork (leaf 35738356211743) (leaf 4227341)) (.fork (leaf 4210987) (leaf 4227369))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 130304812884013)) (leaf 55056939)) (.fork (leaf 4407767) (leaf 99513654517813))) (.fork (.fork (leaf 53926305) (leaf 105015240155183)) (.fork (leaf 141304358772929) (leaf 45099130993)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 435857973953)) (.fork (leaf 861672762837928402911926845516) (leaf 137997233135739))) (.fork (.fork (leaf 42334217707533) (leaf 134702322573365)) (.fork (leaf 55646835) (leaf 123708011454617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 16 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 35736342732825)) (leaf 114912724066449)) (.fork (leaf 53795217) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 69826438094895) (leaf 68725718491165)) (.fork (leaf 4432411) (leaf 4260111)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 1262776220732490710621275799678)) (leaf 53331750412365)) (.fork (leaf 4522497) (leaf 4407687))) (.fork (.fork (leaf 134702591025205) (leaf 133606032564323)) (.fork (leaf 52229017165851) (leaf 1267728283084220674327277469824))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4309347)) (leaf 134705544077493)) (.fork (leaf 65424633258023) (leaf 43354087511))) (.fork (.fork (leaf 66527500640313) (leaf 1208304440598833875863278518376)) (.fork (leaf 24740152582149) (leaf 35736342749209)))) (.fork (.fork (.fork (leaf 52828443) (leaf 4268551)) (.fork (leaf 119307280507029) (leaf 4424137))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 55990941)) (.fork (leaf 1143928535060736335292688089166) (leaf 15971647750865510403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 643)) (leaf 123709622509769)) (.fork (leaf 990414902064898750246514917392) (leaf 53328528777233))) (.fork (.fork (leaf 51809779796) (leaf 125907840344261)) (.fork (leaf 713101822022495500225963294736) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 56924943)) (leaf 1267728283084220674327277207680)) (.fork (leaf 95117218521101) (leaf 4571553))) (.fork (.fork (leaf 42682916941) (leaf 80823165411331)) (.fork (leaf 124808194449539) (leaf 625))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 66528305913909)) (leaf 599)) (.fork (leaf 58022805) (leaf 133606166782051))) (.fork (.fork (leaf 48453926946) (leaf 53746059)) (.fork (leaf 58186665) (leaf 846815668756377456688769843222)))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 123709622067353)) (.fork (leaf 4497955) (leaf 4211039))) (.fork (.fork (leaf 62125695672361) (leaf 4424081)) (.fork (leaf 4530727) (leaf 1109271653573455062323789299776))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(monoC true 30 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4440501)) (leaf 46843117578)) (.fork (leaf 4334095) (leaf 51129237069837))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 85221614641283)) (.fork (leaf 4276533) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 931005867666333557036501762104)) (leaf 871577492225609516479488393296)) (.fork (leaf 57613155) (leaf 452637237995))) (.fork (.fork (leaf 4391269) (leaf 46732801155093)) (.fork (leaf 68725718556749) (leaf 438945358537))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4506057)) (leaf 55958169)) (.fork (leaf 50601672770) (leaf 476665144109))) (.fork (.fork (leaf 16079800114231795843) (leaf 141304358969537)) (.fork (leaf 72019286728707) (leaf 53332690001999)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 4301323)) (.fork (leaf 58399683) (leaf 68725987057749))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 37933755179011)) (.fork (leaf 56171187) (leaf 58219437))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(monoC true 30 11 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 58039191)) (leaf 67627683438675)) (.fork (leaf 99515801968661) (leaf 24740957921293))) (.fork (.fork (leaf 4374829) (leaf 1247920940039705221737177612408)) (.fork (leaf 635) (leaf 466060649233)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 585)) (leaf 53582199)) (.fork (leaf 4588027) (leaf 679))) (.fork (.fork (leaf 4440533) (leaf 66528306044981)) (.fork (leaf 58384717) (leaf 114912724066501))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 118207768879239)) (leaf 4325755)) (.fork (leaf 45636067449) (leaf 56744697))) (.fork (.fork (leaf 4571523) (leaf 1005262323854377006304043515926)) (.fork (leaf 139100905971885) (leaf 62127843434573)))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 1064700371882249584611865968782)) (.fork (leaf 4424129) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 53330676293661) (leaf 466194883345)) (.fork (leaf 35737953542169) (leaf 4407755))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(monoC true 22 9 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 1064700371882249584611597336622)) (leaf 4358525)) (.fork (leaf 106113677861009) (leaf 136905775554793))) (.fork (.fork (leaf 4563499) (leaf 52228882915351)) (.fork (leaf 665) (leaf 1238016210762704572061983604852)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 871577492225609516479219892256)) (leaf 74225826193411)) (.fork (leaf 120406926319643) (leaf 112706183602245))) (.fork (.fork (leaf 4407791) (leaf 58384695)) (.fork (leaf 464718308107) (leaf 4243741))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 737863646672391243276268879882)) (leaf 131407143362735)) (.fork (leaf 57105189) (leaf 22541666230281))) (.fork (.fork (leaf 4571543) (leaf 681)) (.fork (leaf 35736342732817) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 866625127531766708720460480542)) (.fork (leaf 53959077) (leaf 4292929))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 442032743119)) (.fork (leaf 4587989) (leaf 30239724216359))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 69827109511223)) (leaf 1188499817268446144018875940960)) (.fork (leaf 1247920940039705221736103870584) (leaf 26941055115281))) (.fork (.fork (leaf 110511187370119) (leaf 5021748)) (.fork (leaf 80823433846787) (leaf 58384753)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4407779)) (leaf 139104127393965)) (.fork (leaf 121509793800269) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 67626206978075) (leaf 4227345)) (.fork (leaf 40669405231) (leaf 62126769446957))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 51129505521691)) (leaf 911196409186092209084383756336)) (.fork (leaf 96214716899371) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 58384741) (leaf 138005152948451)) (.fork (leaf 668530540958600925356459376646) (leaf 127007486189767)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4506063)) (.fork (leaf 140204713140347) (leaf 53332555735117))) (.fork (.fork (leaf 461496689413) (leaf 58384765)) (.fork (leaf 136904298930377) (leaf 137996964618331))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 452905706219)) (leaf 4407743)) (.fork (leaf 4489679) (leaf 4276531))) (.fork (.fork (leaf 53598585) (leaf 53332555735073)) (.fork (leaf 4325725) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 54499815)) (leaf 26939175854089)) (.fork (leaf 31339638497305) (leaf 50467438656))) (.fork (.fork (leaf 4292987) (leaf 4473289)) (.fork (leaf 138005018599603) (leaf 66524279136309))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 99509896421429)) (leaf 96214716899343)) (.fork (leaf 688339998553290462583100424198) (leaf 4456911))) (.fork (.fork (leaf 119311441764505) (leaf 467805692693)) (.fork (leaf 4424161) (leaf 4588003)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 4555257)) (leaf 4522465)) (.fork (leaf 445388595929) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 56548065) (leaf 127005875364007)) (.fork (leaf 57088803) (leaf 445120127705))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 443777786579)) (leaf 629)) (.fork (leaf 4440475) (leaf 4440469))) (.fork (.fork (leaf 97318390046765) (leaf 4309291)) (.fork (leaf 69827243729007) (leaf 51132727140421)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 103916265447477)) (leaf 53332690051153)) (.fork (leaf 58384693) (leaf 62129722662957))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 53401953)) (.fork (leaf 48934106603603) (leaf 72019286745091))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1158785629363652716749034913876)) (leaf 250)) (.fork (leaf 56187573) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 139104664330421) (leaf 4235779)) (.fork (leaf 68726792233005) (leaf 443375084243)))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 4391281)) (.fork (leaf 101716972740661) (leaf 95118829920301))) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 39192829977)) (.fork (leaf 1084509830362490931464203714614) (leaf 99509359386645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 112707257475149)) (leaf 130304007577645)) (.fork (leaf 4587981) (leaf 54548973))) (.fork (.fork (leaf 141304358510783) (leaf 99513654550581)) (.fork (leaf 48933703852101) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4260201)) (leaf 4456865)) (.fork (leaf 4432411) (leaf 53328528793617))) (.fork (.fork (leaf 138003407790235) (leaf 4374825)) (.fork (leaf 4391279) (leaf 119311307448473))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4374849)) (leaf 4596271)) (.fork (leaf 53330676293663) (leaf 29140078338053))) (.fork (.fork (leaf 476933612333) (leaf 460288582399)) (.fork (leaf 615) (leaf 112705378295821)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 55433817)) (.fork (leaf 655) (leaf 29139004497941))) (.fork (.fork (leaf 58384665) (leaf 44025258081)) (.fork (leaf 58006419) (leaf 649))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 53762445)) (leaf 461765157637)) (.fork (leaf 4292907) (leaf 57252663))) (.fork (.fork (leaf 42334217805837) (leaf 452771472107)) (.fork (leaf 106114751783085) (leaf 51133264076869)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4276581)) (leaf 4227357)) (.fork (leaf 110511187435657) (leaf 4465183))) (.fork (.fork (leaf 53565813) (leaf 4571545)) (.fork (leaf 55253571) (leaf 67627817787491))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 141303419248833)) (leaf 91819355463811)) (.fork (leaf 97318524477487) (leaf 4243755))) (.fork (.fork (leaf 4374827) (leaf 69827109511255)) (.fork (leaf 141304358985975) (leaf 4522453)))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 5218911)) (.fork (leaf 130) (leaf 53385567))) (.fork (.fork (leaf 4473321) (leaf 139105066262651)) (.fork (leaf 53332555767885) (leaf 990414902064898750246649167888))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 5021876)) (leaf 4588001)) (.fork (leaf 4473239) (leaf 62129856700463))) (.fork (.fork (leaf 67626072629275) (leaf 136905641074869)) (.fork (leaf 1223161534459014884902752075886) (leaf 132506789388489)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 7129)) (leaf 69823350956087)) (.fork (leaf 132503030833297) (leaf 69825498701903))) (.fork (.fork (leaf 55531042021381) (leaf 47245819920)) (.fork (leaf 99509627953173) (leaf 22541666164743))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 464584073995)) (leaf 111610833232003)) (.fork (leaf 1079557465668652625655670014100) (leaf 55810695))) (.fork (.fork (leaf 56367819) (leaf 698225385127853240133640929290)) (.fork (leaf 940910596906454227163330347068) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 72018749874179)) (.fork (leaf 85214097530891) (leaf 4407683))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4227433)) (.fork (leaf 69823350956063) (leaf 96211495673871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 4555261)) (leaf 469282267927)) (.fork (leaf 48051224604) (leaf 84122371432583))) (.fork (.fork (leaf 4325757) (leaf 172)) (.fork (leaf 123710025162959) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 138003542139035)) (leaf 470758843163)) (.fork (leaf 52212482138) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 135805190037703) (leaf 757673105447744466510940487698)) (.fork (leaf 140204578857083) (leaf 454113813233))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 633)) (leaf 4555235)) (.fork (leaf 1143928535577249675705230868558) (leaf 59930430972003))) (.fork (.fork (leaf 4538779) (leaf 43085619283)) (.fork (leaf 4407759) (leaf 57990033)))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 35737416605713)) (.fork (leaf 55073325) (leaf 135805324288227))) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 4243813)) (.fork (leaf 439079592649) (leaf 4522395))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 68726792429613)) (leaf 51944013910)) (.fork (leaf 4473267) (leaf 95119232573485))) (.fork (.fork (leaf 4260137) (leaf 1109271653573446052925511303232)) (.fork (leaf 141302345244833) (leaf 99517816152117)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 33538661785629)) (leaf 4473301)) (.fork (leaf 29138736029701) (leaf 131404458745903))) (.fork (.fork (leaf 18143082831881) (leaf 128108608643239)) (.fork (leaf 4391267) (leaf 46574649350))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 836910939368709853920291733522)) (leaf 56892171)) (.fork (leaf 141304358969569) (leaf 51132995575837))) (.fork (.fork (leaf 43756789853) (leaf 62128917192783)) (.fork (leaf 39033266823171) (leaf 56154801)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 767577834835439091427274276886)) (.fork (leaf 473577759523) (leaf 54712833))) (.fork (.fork (leaf 4243837) (leaf 1030033819615609698666218192928)) (.fork (leaf 62129454227497) (leaf 827006209981051255601953849414))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 138005287166179)) (leaf 114912858317001)) (.fork (leaf 44) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 67627952005219) (leaf 4473223)) (.fork (leaf 69826572574767) (leaf 139105067032699)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 55089711)) (leaf 14844816416771)) (.fork (leaf 4506031) (leaf 43433863553039))) (.fork (.fork (leaf 107211712913411) (leaf 133)) (.fork (leaf 965653078595662189055595044870) (leaf 461630923525))))) (.fork (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 56515293)) (leaf 96218475782191)) (.fork (leaf 127007083520135) (leaf 226))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 68725987057741)) (.fork (leaf 53778831) (leaf 53286355050)))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 476799378221)) (.fork (leaf 4555201) (leaf 461899391749))) (.fork (.fork (leaf 124802288099427) (leaf 470624609051)) (.fork (leaf 4325661) (leaf 58384737))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 13 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 20 5 (by decide)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(incC true 20 41 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 125908377215173)) (leaf 45631544647683)) (.fork (leaf 444985893593) (leaf 1267728283084220669928156954752))) (.fork (.fork (leaf 88520954880137) (leaf 55827081)) (.fork (leaf 101716973494325) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 1188490447982663666200514658400)) (leaf 56138415)) (.fork (leaf 641) (leaf 124808731320451))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4440451)) (.fork (leaf 827006209981051255601953816590) (leaf 1084509830141125496230477217846))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 53332555702301)) (leaf 66526426882133)) (.fork (leaf 4522451) (leaf 54319569))) (.fork (.fork (leaf 62125695672337) (leaf 4227441)) (.fork (leaf 792339658304644129070137081888) (leaf 802244385921482852506127581188)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 841863304062557166928214392852)) (leaf 792339655980340863884071403552)) (.fork (leaf 18143888236565) (leaf 66524816023605))) (.fork (.fork (leaf 130307497500845) (leaf 62128917192721)) (.fork (leaf 911196408632676376074215096368) (leaf 2163392811492445440261135065858036871672676356))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4366867)) (leaf 663578176264681548157429039108)) (.fork (leaf 4530727) (leaf 4440549))) (.fork (.fork (leaf 58384681) (leaf 990414902064898750246649135120)) (.fork (leaf 4424149) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 473711993635)) (leaf 1084509830362490931463398277174)) (.fork (leaf 137997098901619) (leaf 119311039013063))) (.fork (.fork (leaf 4424097) (leaf 42414448713)) (.fork (leaf 137997233119347) (leaf 123709085556937))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 34637770743847)) (leaf 4456953)) (.fork (leaf 68727060930605) (leaf 4505987))) (.fork (.fork (leaf 25841275035655) (leaf 4522493)) (.fork (leaf 35737416605737) (leaf 35738356146207)))) (.fork (.fork (.fork (leaf 673) (leaf 121510062301261)) (.fork (leaf 583) (leaf 72019286777859))) (.fork (.fork (leaf 623) (leaf 4227421)) (.fork (leaf 43432789811215) (leaf 577))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4260209)) (leaf 58384685)) (.fork (leaf 55528894341157) (leaf 4456929))) (.fork (.fork (leaf 28039358603267) (leaf 38655893521)) (.fork (leaf 85214231748619) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 85218258296859)) (leaf 140204444672231)) (.fork (leaf 136904298930329) (leaf 432904823479))) (.fork (.fork (leaf 40132468775) (leaf 54729219)) (.fork (leaf 4587977) (leaf 4374835))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 47380054034)) (leaf 99513654485013)) (.fork (leaf 53008689) (leaf 440556167885))) (.fork (.fork (leaf 62127843418129) (leaf 1010224360840251973481186525208)) (.fork (leaf 4522421) (leaf 911196409186092210183895384112)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 4506085)) (.fork (leaf 136901614297269) (leaf 56695539))) (.fork (.fork (leaf 4276601) (leaf 871577492225609515379708264480)) (.fork (leaf 136905775440087) (leaf 4571575))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(monoC true 11 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 66524279119897)) (leaf 4473241)) (.fork (leaf 54909465) (leaf 4334095))) (.fork (.fork (leaf 55450203) (leaf 117110136316053)) (.fork (leaf 68727329169461) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4489665)) (leaf 136903762026697)) (.fork (leaf 631) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 31339772813353) (leaf 18143888236557)) (.fork (leaf 98416693764227) (leaf 53221707))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4571567)) (leaf 123709890928845)) (.fork (leaf 4235779) (leaf 54893079))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4424141)) (.fork (leaf 4301323) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 56351433)) (.fork (leaf 58384761) (leaf 42280214599))) (.fork (.fork (leaf 4210971) (leaf 451160662759)) (.fork (leaf 106114751766673) (leaf 64328745918563))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 7 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(endC h 59 true (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 69825364418639)) (leaf 4260161)) (.fork (leaf 96214716899367) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 470893077275) (leaf 440690401997)) (.fork (leaf 138003407855771) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 127005338427527)) (leaf 671)) (.fork (leaf 22541129293829) (leaf 134702322327605))) (.fork (.fork (leaf 49796268086) (leaf 4276579)) (.fork (leaf 569) (leaf 1138976170440675999679115264076))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 120406926254107)) (leaf 653)) (.fork (leaf 14844279480323) (leaf 54628696190))) (.fork (.fork (leaf 4456857) (leaf 26941189365777)) (.fork (leaf 4227373) (leaf 4374837)))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 58384669)) (.fork (leaf 11545476112387) (leaf 123709622395033))) (.fork (.fork (leaf 7194383321030331514884) (leaf 66526963769431)) (.fork (leaf 45501833335) (leaf 53332287348821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4268551)) (leaf 822024830477183337389646970892)) (.fork (leaf 64328477483107) (leaf 41743278143))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 58384727)) (.fork (leaf 35737953558581) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4227381)) (leaf 1138976170883411369896696709196)) (.fork (leaf 1158785629363652716749034520660) (leaf 96216999387271))) (.fork (.fork (leaf 53017886822) (leaf 141303956119745)) (.fork (leaf 98) (leaf 4555237))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4292877)) (leaf 4596271)) (.fork (leaf 443643552467) (leaf 141300197744801))) (.fork (.fork (leaf 4440523) (leaf 55777923)) (.fork (leaf 5014110) (leaf 140204444672215)))) (.fork (.fork (.fork (leaf 4424189) (leaf 141304224751809)) (.fork (leaf 48856629288) (leaf 4391293))) (.fork (.fork (leaf 469013799703) (leaf 4456897)) (.fork (leaf 114912455172233) (leaf 112706183602251))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 62125695688749)) (leaf 121510330736837)) (.fork (leaf 57662313) (leaf 58384657))) (.fork (.fork (leaf 54696447) (leaf 4489627)) (.fork (leaf 35738356211759) (leaf 57809787)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 657)) (leaf 4440493)) (.fork (leaf 464449839883) (leaf 467671458581))) (.fork (.fork (leaf 57056031) (leaf 1158778375661147563935220793428)) (.fork (leaf 46732801122309) (leaf 56564451))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 137997098901595)) (leaf 4571547)) (.fork (leaf 66526426865689) (leaf 4440499))) (.fork (.fork (leaf 106115288719541) (leaf 1143928535577249675705230868622)) (.fork (leaf 4309361) (leaf 1163730740281207899548793618518)))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 41877512257)) (.fork (leaf 1030033819615609698666218127392) (leaf 127008962797667))) (.fork (.fork (leaf 4292909) (leaf 4260175)) (.fork (leaf 69827243532351) (leaf 69826975031351))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(endC h 7 true (by decide))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(monoC true 21 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 61029271330831)) (leaf 445254361817)) (.fork (leaf 58384725) (leaf 120406925860891))) (.fork (.fork (leaf 435992208065) (leaf 139103053717709)) (.fork (leaf 1129071441495703231432567619656) (leaf 26)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4456849)) (leaf 463241732871)) (.fork (leaf 68727597867061) (leaf 455858856691))) (.fork (.fork (leaf 123709622493337) (leaf 140200551833775)) (.fork (leaf 139103322218701) (leaf 16084304263614980227))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1129071441495734758279226654792)) (leaf 112707257376845)) (.fork (leaf 693292364427837485998026178580) (leaf 58384719))) (.fork (.fork (leaf 122) (leaf 40133315338245)) (.fork (leaf 645) (leaf 66528037642341)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 62128917192781)) (.fork (leaf 47830836371463) (leaf 4522393))) (.fork (.fork (leaf 106115691372719) (leaf 64328208916533)) (.fork (leaf 955748349207967563039883952259) (leaf 1247920940039705221737177874552))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 23641312026627)) (leaf 133605897429091)) (.fork (leaf 58203051) (leaf 136904298930389))) (.fork (.fork (leaf 4325665) (leaf 43488321625)) (.fork (leaf 593) (leaf 7147429601283)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 123709085573321)) (leaf 136901614280857)) (.fork (leaf 439213826761) (leaf 116008879808643))) (.fork (.fork (leaf 4571585) (leaf 56711925)) (.fork (leaf 57645927) (leaf 140202833862863))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4465183)) (leaf 85214231765019)) (.fork (leaf 117111747322053) (leaf 125906229502117))) (.fork (.fork (leaf 4325659) (leaf 8246941245443)) (.fork (leaf 54532587) (leaf 85222151577731)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 58384767)) (leaf 54680061)) (.fork (leaf 100617059360903) (leaf 13745036271621))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 478410187567)) (.fork (leaf 105015105675311) (leaf 53331750395921))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 53331750412305)) (leaf 436126442177)) (.fork (leaf 464852542219) (leaf 55417431))) (.fork (.fork (leaf 4489723) (leaf 4276563)) (.fork (leaf 52883652708) (leaf 140203773255855)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4243805)) (leaf 5218380)) (.fork (leaf 130303739076653) (leaf 460154348287))) (.fork (.fork (leaf 96210421899303) (leaf 130305886822477)) (.fork (leaf 1247920940039705215139034103928) (leaf 4358445))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 135805726941411)) (leaf 95115071070253)) (.fork (leaf 44531361882121) (leaf 4407707))) (.fork (.fork (leaf 123708011454609) (leaf 4506087)) (.fork (leaf 1010224360840251973481320841240) (leaf 1143928535577249675704961974350)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 57269049)) (.fork (leaf 56908557) (leaf 4555259))) (.fork (.fork (leaf 53205321) (leaf 134702322065461)) (.fork (leaf 639) (leaf 4563499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 12644987756547)) (leaf 4522491)) (.fork (leaf 136905641205941) (leaf 4260217))) (.fork (.fork (leaf 4227393) (leaf 4538755)) (.fork (leaf 871577492225609516479488393248) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 106115288703129)) (leaf 473980461859)) (.fork (leaf 4456905) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 112706183635021) (leaf 132505178579089)) (.fork (leaf 1015176725534081272640691126410) (leaf 107212249784323))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 125909316690019)) (leaf 52231030431771)) (.fork (leaf 911196409186092210184164016208) (leaf 139104933028021))) (.fork (.fork (leaf 96214717030447) (leaf 4342113)) (.fork (leaf 434515632827) (leaf 57072417)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 24740957888517)) (.fork (leaf 112711552868493) (leaf 4211043))) (.fork (.fork (leaf 130303739125805) (leaf 35738221977645)) (.fork (leaf 4440573) (leaf 85221748859011))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4440525)) (leaf 140200686117039)) (.fork (leaf 137997233119323) (leaf 851768033450251791294456725528))) (.fork (.fork (leaf 42145980485) (leaf 69825498701855)) (.fork (leaf 123709622493385) (leaf 4473337)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 55531042086981)) (leaf 1129071441495734758279361364040)) (.fork (leaf 437334549187) (leaf 96210421899279))) (.fork (.fork (leaf 22541129293831) (leaf 56498907)) (.fork (leaf 53332690001951) (leaf 469148033815))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 99517815234611)) (leaf 18144022437905)) (.fork (leaf 4489725) (leaf 4211027))) (.fork (.fork (leaf 4424185) (leaf 61028197523471)) (.fork (leaf 54494462076) (leaf 69827243663455)))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 54335955)) (.fork (leaf 841863304062539150880236142612) (leaf 67627683438643))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4522489)) (.fork (leaf 4456961) (leaf 55040553))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 53025075)) (leaf 4276521)) (.fork (leaf 647) (leaf 463107498759))) (.fork (.fork (leaf 136903762026649) (leaf 123705863905425)) (.fork (leaf 105015105871919) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 53332287348761)) (leaf 727958917284696619459446849542)) (.fork (leaf 53332555767837) (leaf 4972590))) (.fork (.fork (leaf 4538769) (leaf 4358465)) (.fork (leaf 4497955) (leaf 67626072694811))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 29139004465157)) (leaf 53942691)) (.fork (leaf 53332689936415) (leaf 4473271))) (.fork (.fork (leaf 54352341) (leaf 62129722466349)) (.fork (leaf 4309317) (leaf 52642485)))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 4309293)) (.fork (leaf 16079734143533146123) (leaf 4342045))) (.fork (.fork (leaf 4489697) (leaf 136904835899593)) (.fork (leaf 443509318355) (leaf 891386950410702958152473182248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 119311441272983)) (leaf 141304224555201)) (.fork (leaf 127008828317795) (leaf 53188935))) (.fork (.fork (leaf 119311307448517) (leaf 742796666782183246296282071052)) (.fork (leaf 437603017411) (leaf 133605898084451)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 112705378295877)) (leaf 67626341195803)) (.fork (leaf 128108608643271) (leaf 136905775440055))) (.fork (.fork (leaf 55614063) (leaf 136903762043081)) (.fork (leaf 4440531) (leaf 42334217674757))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 437468783299)) (leaf 4571537)) (.fork (leaf 136905775308983) (leaf 47782756376))) (.fork (.fork (leaf 17044108140551) (leaf 66524279119913)) (.fork (leaf 135805189939383) (leaf 76424849481731)))) (.fork (.fork (.fork (leaf 4538837) (leaf 119311441764553)) (.fork (leaf 935920755438411884356153589818) (leaf 55466589))) (.fork (.fork (leaf 141304224751841) (leaf 1193447346517305449837751713954)) (.fork (leaf 1138976170883411369896697167948) (leaf 56875785))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(monoC true 15 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 1010224360840251973481320742936)) (leaf 131407277777123)) (.fork (leaf 68725718556701) (leaf 4243757))) (.fork (.fork (leaf 132505178579145) (leaf 57731139264581)) (.fork (leaf 473846227747) (leaf 861672761804897222335639683100)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 53975463)) (leaf 118211393167559)) (.fork (leaf 4325697) (leaf 26941189365801))) (.fork (.fork (leaf 44964896879) (leaf 100615582834823)) (.fork (leaf 54876693) (leaf 4538849))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 58384705)) (leaf 1109271653573455062324326301760)) (.fork (leaf 35737416622125) (leaf 38521659407))) (.fork (.fork (leaf 94018647187587) (leaf 475322802985)) (.fork (leaf 1064700371365736244199323451438) (leaf 44531361898505)))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 110510650499207)) (.fork (leaf 99517816021045) (leaf 4309289))) (.fork (.fork (leaf 51407077454) (leaf 57826173)) (.fork (leaf 4407783) (leaf 139104664461493))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 57629541)) (leaf 931005867666333555936184696888)) (.fork (leaf 140204578660475) (leaf 56335047))) (.fork (.fork (leaf 57285435) (leaf 53002939)) (.fork (leaf 56531679) (leaf 124807791796355)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 95115071037483)) (leaf 125909315919971)) (.fork (leaf 4227417) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 114912858316945)) (.fork (leaf 52822711) (leaf 673482905652448238364382052364))))) (.fork (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4260113)) (leaf 85218258313243)) (.fork (leaf 66527500738601) (leaf 4473299))) (.fork (.fork (leaf 139105067229307) (leaf 4555265)) (.fork (leaf 29140078370853) (leaf 127008828350631)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 15976151900248694787)) (.fork (leaf 55530505150469) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 42686259806) (leaf 13745036271623)) (.fork (leaf 136904835801289) (leaf 72018481422339))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28f443b8a3e953f28f4109823c953b28f432a823c924f249c51e4a9b947a08a451f4a99873628f254bc0af14792a564278a3c9527162451e4a91853a28f2547c6d514792a36418856d01712a2e2b58449090607e43ca813095131aec1244a87801e2a061788432945f28bc515888d0062125c1388281040e05542e38a32948328f44a5894714812a163be858708ba29e44fb89f513e212b41c38a851456223451789f713ea081c0aa8a770b8e0ab4519839905020b9c24b83c50436042c5404a8584e200c418f821b0502042c541c95514ab0c9c52a81aa950310b40d54a798eae27d453c4a7f841e19444ef89e30eb529f627e83d494f71d5c53cc7b7035529de515888d130225f410381550b8e28c253ac83514e712a44374a7191ca0742537ca5d012e17642904a6d89ce12b41c3895500620c7c10d8281021627cc21681aa94d71f8c289823094d3203c53488c911961e74204806b077d29a6514874f01a21a4c035879d119e1022533ca2b111a081c0aa85c7146d299652e844f012e2994480822c94cb15c438b852094c715c452ec1b514c31bd40f3880f14be298446588cf14b9298653082530c5e1bd415b81e710a601ac4cd840894c303441df874f145223243ce8995132e1024429853f056e18ba52fc8cd11a229764408a290f3a296e349874e94b324a442c4a5784e20c7c1c34a53945e06bc048870f0eba18fc43e884d08ba294c19f84f30792174432680f9049227d44fb81ab0502125c10d89f102160c9c52ac42d0d35294e515888d145e293c1cc827105ce081c0aa8a450b8e042c51b821b092e0a02525ca4b06f929463be8a4f8b0e117452680310436042c2568a45070e0b9c18f8399050228841564a4d8eae139c3db869b1485292e44f802b0a16292629089010459291e1ab8408948b04fc1e28545085a290e19389ed035529060f4804e947f203451d4a3d8a7228ee320836a94731484480822c946f286450e8a3586ee25e43254a3392f625fc518c377142e192a517c829145b1f24515c88d059128a62de84c0944f0dd42324a25806a1192511c1d908c92886232880102f5287e232823f02f5287623283ad02f5286e232873d02f52866232817f02f5285e23282f902f5285623283850cf9284e232809b0cf92846232883d0cf9283e23285790cf9283625c852c9417070c2964a098efe19f2503c1ad0cf92816433867c9407167433e4a01855e19f24ffc6ed0cf927f620f867c93f7031433e49f98bde19f24fbc67d0e5e0eaa4fac67d045e0eaa4f9c67d0ce20eaa4f8c67d10ae0eaa4f7c67d0b220eaa4f6c67d0db60eaa4f5c465032a02f24f4c465061602f24f3c465002a02f24f2c465115a02f24f1c67d0d060bd24f0c67d07620bd24efc67d01860bd24eec67d0e7e0bd24edc8210a592766146852c93af0fcc29649d58c0214b24e9c3350a592746190852c939f14b4019823c939b14b4430823c939714b4153823c939314b4372823c938f14b420a823c938b14b4092823c938714b40eb823c938314b430e823c937f0e5c05e49bd817a212c39d49bb817a0a6439d49b9817a1a1c17a49b7817a0ecc17a49b5817a031c17a49b3817a1d1c17a49b185ae14b24d7c2f5089a02f24d6c2f502be02f24d5c2f50fae02f24d4c2f50a1202f24d3c0cf05e926963a682f4934711d417a49a1802e0bd24cfc2f50f2e00024cec2f5037a00024cdc2f5067200024ccc2f5008e00024cbc2f50b6200024cac2f5058200024c9c3db02f52646078817a931f1ddc0bd498d864a05ea4c5c05b02f526260bd88c108c9261e0bd85f508c92616177817a930705ec3fc8464930305ec11b846492ff05ec1d1846492fb05ec42d846492f705ec151846492f305ec370846492ef05ec37b83aa92eb05ec21483aa92e705ec09e83aa92e305ec3da83aa92df0d9411e496d80f208f24b5c81d047925a62a7823c92cf098c11e49658d4a08f24b1c7f30755258628f83aa92bf08ac1d5495d8cda0eaa4adc3ab080e19f24acc3ab097e19f24abc1c9075525561d581fd0cf9254e0bd810d0e7525460bd878f0e75253e0bd84af0e7525360bd81b90e75252e44e823c9293050c11e49478f7208f24a2c4ed0479250e0f8823c928318e411e493f86c608f249ec81b047924ee2a5823c9273097c11e49378d3e08f249ac23d00b214b2499c52f047924c611e82410a5924be11e84670a5924b611e81810a5924ae11e88bf0a5924a611e80b50a59249e1bf823c924b115c39d49238a321cea490c3910e75247e053873a923b182439d491b90f21cea48cc5b30e75245e161873a922b1cec31d80bc9227153439d49118e761a8405e490f8e76037405e490d8e7611fc05e490b8e760c4c05e49098e76007c05e49078e76224c05e49058e760b3405e49038e761c2405e49018e76111c05e48ff8e76100c00048fd8e76044c00048fb8e7612f400048f9847a0ac429648f7826a08f247ac7af047923ce26b823c91e3078411e48ef8c5208f2476c351047923ae00088070e7523a6000824b0e75239e1ae800091cb01d400048e3902e0002470c5470001237e00d800091bb172400048db8596000246cc7070001235e000876f05e92356000849905e9234e00086e305e9234600087a505e9233e00084cd05e92336000834905e9232e000805705e9232600087ff05e9) (q (ReplayFast.packedGroup 6 0x3a25fcc84d10f92f764cf899d175a11742c3833f13c6277c4ee809117521c3c0d4875d108e18fc14b887d03821b4c3d18bdc97ef13dc1354bf5965e06925f9c8b117e30964517c13f175f2ebc10d8031145e299c1384a8b925603525f4c09117521c3c0d4875d108e047c3de82970262091c0e04bdf920e267c4fa8b7717be214c0d581e7055a10b443783c517ce06bc26a8be907da19bc545887d109a17a43658036975302443878ba90eb92f962c3872917c92fbe2798bed81f20f245f5c5d10c992fa61be82d904d62f365e684f697cf0244387875d0c7e21f442682e70bd20e645f2c037067e1ef419b813097c7174419f8be189e60f225efc99f133a2eb45e0809114f21c3c22e875d0b0e18fc19f887d0f7a1b4c0988729066e00da5eec729006d2f6e18f8a2d011d2ea63de8131048e2f5a5dec75f0a221adc3f588cb1252216433a882b0bb61494104846911922c34480871106f22c4431086c7119a1a04122805d164e1974421894b120e15ec46d8a9d177a0a2c3af85110d6e232c49488590cea20ac292820908d2232458689010e220de458886210d8e23343408245074209cc2a185cd115624ac4a58907090a15ec46d8a9d101620ec4c2895512e225dc5588abb176e2ea25dec7dd177a012c4c24bd988aa16d25ebc865147a166a5eaca750e8209ac29a843b05da0d1c5e9c6730db92f461758bcf906a113c1e787c5179b014c5e5c74102361a24230839e979324042908741168a2f1e34483cf08c21f145e2c39f0236014a5e1c31102812f0650d837714af1df45158a5709592e065c08202977f26e44f189e91426060a5decb2f0cea20ac04383a104e60afc455897112ea25dc55886b315762cc431b4bbb81ae1fba5dcc9bb137a286c50f874106ee192c3be8535168e0bb427e867307aa1b742ef8347070e12b43db81ab11160bac534843b03ce09ac53a4bb796721f3a5dac7f71767190c05984c711092ec634d845c975f042c3be4bad920214845d08740973f018c43d8b9f0c452eae4f6863501ae0c9a5d4cb3d07852e9e253894b0f32187c5d2c1bf102a24ca5d1c8810f392e865a283cf0c86221426380b30fee032431381af094213543448461073e046c02984f704d6176441a84a916f21ecc523885310de079c5bb8248973f1ad414b4b9d86861a125cdc9f503552e660fd8b978e82062c3448732972b261c1a64b918b0e11743ab86350bfa20fc45183d51722192c5a38b4d09fa139c1bb83c514360b9c1cc82ac97271d4c49782569723285c50f8377055a28ac1cc827105ce0c7c1e28387095a139a5c7cadf13e20ba42f58295108e1b3424d8ad9135226b44e84b8d92962a5442181be971729941e78643110a131c05987f701921d025c4cb5710a52e1e3218741110a032426387f701652e164ca8408970712a4329822c9703221426380b30fee2dfe064874096fb2cb4123879515b604aa52fc2fd02321e7a523c8d3148e297a5bdcac904aa0d0a5bcc2d90b4a12a441a86530bb228e25bbc999133a29a25bac7e7031d2dce4d88a0d07760a843624b7193aa26c44f089dd0fea2da43c54b6f8d6a20da5b6c31106d92dae3f382fc96d320dc35a88ba96cf11542374b658d1e28ea5b1c29716c31ad40d44b5f8b0a0bc40074b5d85e222ca537c99f133a214c469890914be1024537835714721ecc2ec8b5b0b4929d648089030a42214c2ec8a7496b720d42544b5994ba113c1e7817096af21bc0f34a6382e21d940b08a6296ab27c44fa832703561edc06b4b5386ee0a045158b5184e20c7a5a7cb470c9529564f889f514a92d361038271063e0e1c256877c96970f5427e8376969306bc048870f0eba18fc43e884d08ba139c53c83c505ce0e6419f84f30792174432680f904912d1e44685c6945728ac0aa4a2d945a02125a2c71714c5297604b8a5c94c31e245304b438b7a1f0a51dc1ff14752d062ac8268967f1aa41e54b3d81c61d8259dc48b033d2ce618c8026966f226c2ea4b3585aa1c52599c44b02b92cc63ea8506965f083c3284b2d86f60252595c8310ad92ca614186c0964f0f9c07f4b25865200f2591c86d0b452c8615986f2963f109409b4b1d8f62136a58dc1e30c552c661aa8068962f11c40c94b15860e004a589c8a90bc92c461718720961f1f8c2894b0d8442197a585c38b014128fe2288a3e9613059451f4b078fbe28fa582c50d147d2c0e10b8a3e9603195c51f4aff947e0da429649db93b628fa57ec487147d2bee0118a3e95f3225c51f4af785a628fa57ac713147d2bce0ad8a3e95e3093451f4a3d947e1a2c51e4aef947e032c51e4aed947e064451e4aeb947e0c0c51e4ae9947e004451e4ae7947e229451e4ae5947e178451e4ae3947e0b7c51e4ae1947e1c7451e4adf947e191c2964add8b7a019256dc533147d2b662de83fb05e92b5e2fd8a3c95ab0ccc51e4ad3808228f2568c87114792b3e2d48a3c959b0aec51e4acb947a00a411e494b929628f2564ca3d0bae08f2563c83314792b162b78a3c95870a1451e4ac18d8628f255fc3e914792af60808a3c95771e1451e4ab9836628f255bc32b14792ad651f85e714792ace51f82e514792ac63918a3c955f28f42298a3e955b28f43f28a3e955728f428a8a3e955328f43308a3e954f28fc1c68a3c954b28f40518a3e954728f44228a3e9543) (ReplayFast.packedGroup 6 0x24ac4838901033a1d7c2428b0d11b6236454e88cb11921a3c51d8ba710561c441bc8ba504e6001c4c28a9d11b2236c4a58bfd153a236446d868f14762e9c4158813102a2cf46054bfd837e12d41fe827304121b5c267893312da255a518c3d506e213f43828a309773088c2b14b9f95be2e7a528c90714a130664018c18974b252c25a834b17492d365a6828114321df42568bb906ed24ae495899d133e05c45d68baf12561df44fa89f117fa236c0ce88d91296232c49486b710b20e8413984b5037e19742888b8d120e0244387875d0c7e21f436987ef17be25544bf8327148a06ac06b8be70f6e0ab42568a1b143e0e1c1bb864b0bbe2d1c53e4bdf975e24ac0b88b8b0c4e00ec4fb8bfd11b6067446c894b119624a435b8859074209cc25a81bf0cba14445c686c7119a2f7c140492b975e2ff446d819d11b2252c46589290d6e21641d08273096a06fc32e8511171a241c1248c1101221c3c3ae863f10fa1b4c495895512fe29145f382ad1436287c1bb864b0efa2d1c27e83d50bbe0e1c2568a4d08ba2f92495cb0d090a067449486b7119621641d08273049230445fe88c9120219d4415871106f2236c46c894b096a06fc32e8511171a14941048469046a0dcc29385431256241c3af88cd151a26145418bbd0aee2cf406a4c13886a04c25dec6b711b6067446c894b119624a442c83a104e612d40df87eb11922c34480867510561c441bc80870bb61d7c5de4bf78bb2014c5fb4be984d61762541cbf101221c3c3ae863f15060f142738bc1055a2fa45f98bf1044e0cfc25d8399083a00646094a8381221c3c3ae863f15060b9c056833f0976161c20e85e9182710c401b4bbd977a304a5e0ca2117820a025f4c7bd026213bc19b841d006e183c00c839895071ef409884ef066e107401b860f0bd2161a5eec43507912ff65d786b711b6067446c894b119624a442c83a104e612d40df865d0a222ccc4648b0d120219d4415871106f22e343af84850af62c2c5fe89f113ea05c45ee8a8302e22f7453c899f13ee278c4ef899d119624a442c8525041211a41d082730a86241c480898505022f04542833f0e822fa45d0852097fb2ebc46589290d6e21644648b0d120219d4415871106f2236c0ce88d912960e8413984b5037e19742888b33171a149410484690a8622ac49589070ebe1214363828b161e2c2c54e824917fa3044504895512e225dc4bf8a4515620b9c5598c17055a0e6419f84f30792174432680f909aa24040b887410d1211841cf811b00a60bac3e283cf168a1482504c907130a2cf46054bfd975e09245fe88cb12521adc42c88c9161a240433a882b0e220de459388db033a23644a583a104e612d40df87eb0cba14445998b8d0a8624ac483875f090a15ec5858b3d1412024460d870f12aa25fc3ae8a450c7e0b9c43e8bc7055a30041cc884d0da20a5c19f85e9052a211c3de80370fd220dc09882470f4630344e289c70d8a26bc3324c1b967a241c46589290d6e2164292820908d2236c0ce88d912960e8413984b5037e14444c288c9161a240433a882b0e220de42a1892b0ebe12146054be992562fa46054c1995be28fc3868b9e982f0244387875d0c7e21f436989bb137a279c4f48a1b143e0ddc325877d168e13f41ea85df070e12b4526845d0e52161c01b833f0f7a2ea4098832303520a5442386cd0296125430987a300a2220c18e802f15b601ec4d28ad8982312846084c158d6a184a609cb27165e202c0d2898d0fb930463138b8b02e1303e1118848981b05041af8b3b01a92f1e4f48a1b143e2f1c1bb864b0efa2934601cb47095a2ee627e838707aa177a600c0910e1e1d7431f887d109a0b9c2f48399006e0cfc3de8c0102612f1e048870f0eba18fc43e86d308ba1ca42c38037067e1ef45d481310352211c14b8c01848e3002604c5fd0c69269e1c384ac941312843138b8b02e12dfe5bf87f695172bfc3b94bfd975e232c35b892910b2236c0ce88d912960e8413984b5037e19745998907051605c45fe8249151628244d38a65079e302415681ab085a0f141738399067e13cc1e485d10c9a03e426a87410d1211841cf811b00a61f141754a8b97fa1adc46d819d11b2252c465892910b20e8413984b5037e19742888b8d175e0a2c0b88b8b0c4e092425088db033a23644a588cb12521adc42c83a104e612d40df8b33120e15ec5858a8b12aa25fc52282e7015a07140a682650042140c35d8133178e0244387875d0c7e21f436987ef13d22ee43ab80d708ba1ca46018326978f0ab41cc833f09e60f242e8864d01f213545e34a8b91922c3448088cb0d6e24a442c867510561c441bc83a104e6149410484690a86241c3af8485130a012c59e8a8a9817012c06a4c0998121e6c5f98668981326ec4de89e914422b6453486cd0a2e079c14a87e7064611b44fc853117ae04c437e82650042140c35d813317aa0baa603c31104c13016135811b00a613da5e3c2eb14ca2f1c3a04c038b0e00dc19f87bd175204c40d4805f108e0a5c600c7a303812ffe08d80530f892ff64648b0d1202232c35b892910b219d4415871106f2236c0ce88d912960e8413984b5037e19742888b33171a149410484690a8624ac3af84850af62ff45d789f113ea06ac2168b0b02e22f7434d832712aa241c025898497fb2cf406a4bfb965e))) (q (ReplayFast.packedGroup 6 0x5c4048870f0eba18fc43e86d30fde241c636890701221c3c4798a951296132c3fe81bf186e31446248bc1055a259462a86a7087a077a624c90718920714048870f189610f40ef4c5181221c3c3ae890718a22f041568965185e294c3be4c2f8c7e21f44268b31120e291417385e907320cfc30787bd185e1354365866f14c22f3c1754c2f806e0a3c09884ef083a22640668c5898a32ccc4838c49038a02443878c4b18a2077a61bcc37152a23cc4a584cb037e2ccc048870f13ce27ac6178bc114f2092450d8377145609c44b28a510792174432680f909aa30a2617c45d0b0e0cfc27983c90d4e17440ef864d087a30bc61884d4986f241c1568a9511e6252c26581bf186e0a3c6268c47087a077a626c965120e24d439c82ad189a024438786a709e62c1c19f4c4d83be2a54479894b099606fc61b828f01221c3c3ae863f10fa213422e8b33160e0cfc30784f3079217443268c4d167a2eac2988327145e1a6c2f48c21006e30e459c8b9298732d345a388c70e72241c5c9895703561b5c2c584590ef209cc1b980490b9a06143688bb7130a0a541b68767065a30e42ba841c97572eac59c8b929757240443d8297108e20dc4e789e1049203e426a8521168a0f3c3a0868908c20e7c08d80530f8a0baa626ca4d08b931b62208b4d12ca31b45048bab189931b6156884d149a1172613c8f3153a252c242892b094e28ec34786b71266187c4158813088a1d7c6134a6f82e229bc1754c6b93ba277c3054c69946e0e1c256877c98cf161c1cc845d055a1d5c612863498cb2cb417b4a33840e28ac5a38a3298c71dcc07583d7052a211c45c84630176173c28089f898672cf4048870f09e61a9c0ef843d0eba1ef40988c35071e30ca630c531173d317e59e8151172531764aa8a4505ce161c1cc845d055a300c5264c5b92aa0244387875d0c7e21f436987ef16aa2934124845d0b0e0cfc27983c90ba2193407c84d5185d2ef659688c2989b2d3450d8a21185e0ddc140877d09aa13f45de8c4c98b3255c4c2858b0992061262bc455030d3156279833f073229141734a4f88421a12629ca7908b93146048870f0eba18fc43e890718a2241c4f389eb143630bc1bb877d09aa28ac4b28c5304e2293a629c33f09e60f242e8864d18613146156884d08ba25945264c4f89ce0f142f487290b0e29e45f7cbef049131362fe8a7b0c6a117406b8587064e0cfc4f884f317db2fb41244c4b89ce0f140a689010aaa1a9c2e884f3086a193419f858708ba17a453c82490a421d0407c84d50d1211841cf811b00a613dc13585d9106a298433787950d9604c41478036989302b45f982e7055a0f145e084e6988f024438786a709e60cfc1cc87a317e200da622c4f30d4e077a60bca2d0abe299c60b8280934f269c3be4c4390ea1f8421c4c41887230fe52f851c987b1d0434484609877023c1bb8a2b0abd29f62ef838714f930e659a87870d72192a60cc051063a220a5cfcb030b9e2e7a61bc907055a02443878c37087a077c35384f3067e0e641738965148930de4b280910e1e1d7448382ad152a23cc4a584cb037e2ccc39c8935186e2fcc0e286a709e610d419f81310732091c1738a2f064e28fc60c8b9f16722e4a61bc1df160e0cfc3de8131186a0e3c59e8c32986b0244387875d0f7a04c412385850cfe12740e08ba9093e298a619c2470a3602645c98b3910f60a5c42381a918652c1e1cc82e7145e306c19382710a6228ac1bb8b07173e2ce43868b929867273c5eb89af137226fa618c0f9049227744ef89cf0d5a2db42b94c2f97920baa616c0910e1e1d743de8ba902621274123838f0132273a615c531143e286c4f589e70f46273c41b8847052e184c1fb887b110601442e7870d063a12c2614cbc905d5309e59e80d4984b287c510864b05021df438285fd06e22ef2611c3d50c961c141b84a378882081c13885df063e0f54140837109fa1c1451b4c1b878a28bc273832713de306a5d7cb4d09ce0f141738587073211741568757141218d24e7c3ef139e0422608cb2d18212fc65f88018948b2ebc5224bf397e6089a517ca2f0a8930865d7842c983f161417881ce975b2eb43b64b5592aa2d5252acbaf12aa295260ec83f11460a02537c1af09aa0ed417686730dba0d1c21d8b81179e09ac31384a9094209245bb8b5714dd271e12489c58942189a606ca0f14260aaa600caff141a2c243b98b7d04ee2f1e178849c97ef304c07c84d50d961a24337846114c20e7c41a811b17ed304e32685d107920cdc6094c1b8502305e3be831f134d29462798a51067d282650d8a2106ee0a043be84fd0bfa2ef61ea8ba5914620fa5f7c33f17dd2eb632587050c9130464b88975000524ae4958c11049226744cf8bad02e1298e5958bbe97032e045314c0b877213d40d8492b953a236446d8485033a24ac605894b120e0244387875d0c7e21f45d28a430996104c0df881512652e9654e88d911b612140ce892b18162e92541c2f10b09300e4bf8a1b143e0ddc3258c030ef9290e36987ef12aa290c4bf8be508ba21341568a1b143e0ddc325877d0e0a17f4546c649107e1db438d4a43833618d40f580d714852f965ef83d50bbe0e1c4aa8a4d14fb12b43be4bdf88820dc427e87051465302e4a5896f0a222ff649981bf099e18cc1fe4ba5974a0ee427a81b0974b) (q (ReplayFast.packedGroup 6 0x14825cec0e5173929364aa8a4c9317217c209898b184e2e725dfc907055a31b4048870f0eba18fc43e8a6f161e23cc5df8c690c36132c5c684a714761a3c49d85c30f7d2efe5e5817114de23cc54a894b16922efc636809109ce0f141738399067e1c3c3ae87bd186e2cdc5e5863f10fa1b1c5858b0f120e2ccc04f828f0262290c42184a714761a3c49d828f166631b453786c70af62c2c58788f30c361efc59488271869290e2208a43174a0f5427e837716122df40d488470296125416d8c62977f06fc3cc882b10fe2efc5fe89450d0a1eb45c54bcb986e1d5c31a817118da0244387875d0c7e21f43698a6f0d8e0a2c2bd8b0b161e23cc54a894b120e24041758bcb137626f44f289e7178230945e48b210a421d042738a790c36132c46384d50c9a2d141e28249037e313c2e883cf05ce0f243e280ad09e6014c0e2833f0976046c0a68435073e09942aa80210a061aec0998bd50a6a079c2f98a6918a200dc3f086cb185619740988c6308660e3c0e78883165225243df4c2b8d961f845e084e70d361df45108a1f13d6279c4f289db120e129c51d8c2b0f461a3c53d83271106274c13e8955068a073c3cf8281052a0e3c3f3836d0866161417e8c63103e0124495813110d2167c4d089fd1636087c20e818b0ab62e443ed81df1016044435c4bcb98da0244387875d0c7e21f44838bcb14a631a454a88f314de06c44a48a3294a7241c156828b05d605c44808b4909aa30fc1e787c500a6046c1cf84610d121d02628c8f314de2e345df4bcb98da0244387875d0c7e21f448382ad05160bac0b88901179630dc14582eb18a2129c51d868f127629bc58788f3152a252c30d84cb08261ce43df81bf16662ca42538a3b13a61a3c49d8907055a2fcc0e28c6d01221c3c3ae863f10fa21340b886c70af62c2c479894b12022a74529874118861d0463680910e1e1d7431f887d120e0ab4426817112021b2c01b8bf10bd20e6419f84f3079217443268b9b049203e426a868908c20e7c08d80530f8a0f3c5a28520988730fc1e787c500a6046c1cf84610d1213543be84ad070e312401b87e11882310c62a898b126609e434b8b39185e087c0988c4b086a2fb2529c907055a24045a484d50a422d141e787c500a6046c1cf84610d121d025e5cc691692135461f83cf0f8a2f2c0294c2f848e318c43d8c0f0df5312e4f089e3150a0cfc6164c558efa0ddc5158271063e315412480f90c9a17441e484f3067e0e6462e82e714da0f1262ac9f714aa0a02624cbf10bd20e645cd8bee987f2d142904b9b878a30845cd4c438fc22c744ed8875187e310a628c907055a0a2c175817118da0244387875d0c7e21f46288a6f161e23cc30d84cb171a129c51d868f1276170c3df4c5198d22d2426a89010e821a24230839f0236014c3e28a00977f2c3c2538a3b0d1e24ec2e187be94030f3c5a2852093732a044594c3581221c3c3ae84e714f20f141738399067e13cc3de86a70262077c1238795186a0e3c04c89cf135e26e443d81c1140229ea4dccadb0da20a5c4248295108e088c36680c103521bec5eb807b13722cac56c8869177d30962208a43184a25e45044c69948631a2522c955148929b65368c1a98832c744ed842f0776310261bc17118da0244387875d0c7e21f4145890708ba161c426833f055a13cc1e485d10c9a2c841754bc18efa28842568bc1070d2c863c0813313762f245ea84d503ce03e45bb8248948725ec5214bff873e2ffc1754bc1943e2f02631cadb0f2a154a5e0cbc112f225ec3258281168e300e18f820704e12f066018bc097cb1e545d44ba58eae1edc31a81ab13e61df41408ba50bf9305e53e877d095a0e1c60b823b17ca28da60bcc111186305c62fcad1011d2e8656a88c297fb2c3c47987c7171a1efc3cc84d110fd31b60b88c6d17fa1d044808ba10a4131b64ce8c6c97fb267c636c9c7171529661ea837109fa1c1451a4b558efa27dc4fa819b0bbe0e1c2568b54974f2c3c4798a9512962a74465868f1476129c5d38a59074209cc2dc84b518d92e9e2538b0f12962e9c415887f0f7e065c23d8bfc96ab2d5414088a3035620fc619c5fd03d5319631f80e0976f293422e4c5b8eae1172519c4a7161e252c30d84cb18db1efc0cb81be96cb129c5b24c2781da24ca586cb0516f924ae58e87e10e5529be1458a6f1256129c51d868f0f9a111435e819d0ebe2c34363828b0af6237458588f3152a252c6138c6d12f625ac4c581bf096a09cc36b895698db24d4636817114660244387890718ba0cfc27983c90ba219343ae87bd0c7e183c54a8971153a252c4bb887d14860a9455888f3099606fc39c852b047625544bf897512e6256c62d8c03055a213422e8a5514fa09241ea80f909aa1d043448461073e046c02984f704d6157c5db8b3118ca240409887950cde298441a85d90a412ede5998bb7051e30ca5dbc0910e1e1d7431f887d120e0ab44268a450bd22acc5998037176e2d1c27e837715fe30cc59682f718be023c58081ef18c52ede048870f09e61a9c0ef843d1666192c3938787176e2cb417b8c5f011e09740288345052a0db445c87670ef231844fc4bb781221c3c27986a703be192c3c38727167a10f4599890712020b8461a85e3114e0e3c139882b040a1bc444a8b930ece13645db8b21093e0544359841c98db) (ReplayFast.packedGroup 6 0x2984124866f17ee06ec5d04b5596aa17e462a8bc109ce0f1417380ad038a053413280210a0625ec4bc8a1f0c962d1c10389e713ca252c3d18883039e1e7c1c787e70b0a0bf45e582490d7603e432685d1079213cc19f858708ba2e942af82eb1792108434289db18be274c28e4b5598ce1c1419f837109e60f541e48b550ba2092432680f918a9312661b8631161615ec1458c6d02e22c541ac891b11e6312401b8907055a2fcc0e280910e1e1d7431f887d130e252c5e882eb169231a42fc8a7d17021e8c5f38b9b049203e432685d1079210d460d896706992f9e48382ad05ce0e6419f84f30792174432680f904922f2c2c2838f17cd2e065c087ad13a61a1253ec9070e1e1d7431f887d055a2d2463485f90e8229f45f981c5130e252c61f87a314ce0e3c2c28bcb049203e432685d1079213cc21a833f07320b9c4b38c1b0699299e48387411512252c4808a670d0a10843448461073e046c02987c5079e2d142904a2d8f5a1a1260dca2f12f62b545698acd0262306c1938247145a282c5cf808e987f240426a868908c20e7c08d80530f8a0f3c5a285209473081c2af4b49920e0ab45a484d514712f9e28d8907055a0b9c1cc833f09e60f242e8864d01f209244ce899f137d317e4c385ab011e2b344b3834c94cf276c4c388b3024e147460b85ab1446299c4b3855f18bd2f4661b863111ba0a2c3638c6d02e2246c4798c49006e241c1568a950d960cdc3378a6117a22cc4048870f0eba18fc43e8bf3038a2d24634823b17422f9a5e8c4d517a13126048870f0eba18fc43e8907055a213462484d50e821a24230839f0236014c48082eb0f8a0f3c61f4c5f972a2b340474c1793b6147408a872a91e730dc318891b06b22c540b88c6d0d8e0a2c46e8b0b152a23cc6278037182e1d0446689bb10a624042908a95120e2cc45e084e7078a0b9c05681c514360ddc51586cb07f20cdc3378a61106a176413584f700a6046c1cf84610d121354525864d182617441e484f3067e161c62e8baf08ba2e94220855f0476317a60bcbc109ce0f1417380ad038a053413280210a06305c1758bc9164219342e883c909e60cfc2c3845d14f2092435d842113a61a1260bcbc109ce0f1417380ad038a053413280210a06286c1bb8a2b0e82240429089e713ca26f44dd8907182e0f242798435067e12ec2c38c5d175e11745d2844114f2157c11d82490d7604cc29a82ed0ce61b741a387a311060d140e7879f052a0e3c3f386cd08660bf456c82eb179210ec210826b0d0a17644ed851d0b5620d40478a610cde318c40f813110d22b4420e84431185305e2e8864d16420baa479c907186e1d04544835911e61a14210868908c20e7c08d805302e20a2c60b83cf0f8a0baa62ac4d517920baa627cbc101221c3c3ae863f10fa1b4c62784d517920baa62fcc5f1185305e4808b450a4123ce54a88dd18da30dc48d8631120e0ab44798c1701221c3c3ae863f10fa213422e8b490efa12b41c38c55189200dc58a89d318812f2e4ee89df038131063d18c40982f0244387875d0c7e21f44268c49006e2d2422e8bf3038a2cc41fc8337182e2f9e5f38c13173603e41244aff95fe0eec506877291e7135414581710e821a24230839f0236014c48082eb0f8a0f3c61f4a3992021d043448461073e046c02987c5079e2d142904c37851605c43638c370cde28e446689bb10a61d045308835120214842ec826b1782139c1e282e7015a07140a682650042140c47982ea94971e0407c8133049214d45bb82ed03ce19cc43786dd07da0d1c5258c25829e2092479c3e10dde201445e82330b261854162843b104a0d1c52586dd07da19cc43782ed03ce14d45bb81330d76092251cc9070e821b1c61b866f14c220d40b8828b05d62a24099853505da19cc36e8347087609ac16c85d90ca628e2613cb1d13b61cac18e845e986f30dc6138bc114f2092427383c505ce02b40e2814d04ca008428186bb152a23cc4a5890718da0244387875d0c7e21f43ab8635184a132c0df817117960a2c54e8a4d0a22129c51d868f1276262c2108bc905d529364a4890718da0244387875d0c7e21f461b8c271782287c3ab8635149a28245a3864b14f2092427383c505ce02b40e2814d04ca008428186bb1296309442f8171179629bc1458ba705d62f242108b9c977f0bc439b4c2792922a54479894b120e31b4048870f0eba18fc43e8c2718d2132c0df8b330c361d045df82ad17e607140a682650042140c5e5817114de0a2c5878901153a2e9c51987bf03622ca41758a43006e1b2c61a821f1316312c12486bb08421a24230839f0236014c3e283cf168a148261ac28b18da0244387875d02e22f2c6138c37120e18fc43e8c6914de2e9c175885f0e820ab461a8b7d151210825bec17112021a24230839f0236014c3e283cf168a148261ac7411296241c61a868909aa1df4256838718aa2df462e8a5517dd2a261568bf3038a053413280210a061e04544864d150a2f8a5beca17169a2d1c5ce864a986b2404230839f0236014c3e283cf168a1482521c7410c7e21f448382ad109a240462484d50d1211841cf811b00a61f141e78b450a41295e50b8a1d06ee295c1404b9d973a1a12613c907055a2d2426a828b184e0baa5c6c633053d309e0b889010e821a24230839f0236014c3e283cf168a)))) (q (q (ReplayFast.packedGroup 6 0x3d2680c3110cce26fa67fc3110d22235267ec311033133ee18887e899f30c442024cf78aca1b5c4ab49138aca07cc4894cf58aca19da679c4d103ba2e525cec4d10f322e72678c66f04220a1a677c66f06fa0fb2676c66f106a2982464c8530b1a0cbc09d4bd190a616345e888c899d71ad400689f895e31ad44048af093a31ad424d89d099d31ad411289be99cf1ad42c18ad899cb1ad41d74ce38d6a05aa5bec8c716f933863758b9499bf04b45ca4cdd8bf22e524c2c1851309336e234898499b30e744ab4cd7854a2ac266ac1db1265334e209893299a31b3c5ce4ccf896a2e72666c4cb1739332e0a389129993049c5114cc78552288a662c4171445330e3a289f899830d4c5784cbf82da26fa65ec51b137d32ee3f689be9973145c56c4cb78e3620fa65ac19b0fdd32ce387809099630df40824cad884e32b2657c7b3195b0d5c5144b5f96462d7a587cb230a022d0414b84630092281c3fd4b71961e2dc2630cb2312b2282c6304b9b96822e6a633cb3d18cd2d2659e8b4898332cdc60c4c639626318a597cb2f0ee12cb6596800299572cdc0284b27964e09b2654cb2707a1329e59386ac994b2c9c3b34ca3962a1772650cb0f0fe9327e5878522993b2c3c3984c9b9672154247cc8f90845326658a8330992f2cc40f64c95963203f2649cb15005d324658c8782991f2c642514c8d968210fa645cb410cf1322659686e8990f2cb41554c85966e1bfa641cb1306cd3206589807a98ff2cdc21c4c7d966e220a63dcb2f01b531e6591833a98ef2c8c43d4c7596460702639cb23009131c6589855298df2c8c25b48d591aa0ef261ccb4111112eae58c81e4960f2d042944c47968202ea626cb15114130c658a82da98532cdc44c4a51962609ea5e7cb3709112fb659b831698872cb40be4a53968217025c8cab50e3124ae593838294f72cf406a4c2b967a11e2628cb370ba52f5659b802497fb2cf434b4be392b21cb252acb0f0f7d2df64c486b898972b7c0314c359646182a521cb0f02e528ce4c48890980b2b246024be793b62f9a524cb1d14912e764a581be98d72c8c6354bcb96462f2a60bcb1d182d30365968c0c94832c745204bd7965a2f5a627cb41189d31a65898c6895bb26cc56e4b9595962e5251acb4114692e4e59e8b92975f31745d74a6794ce0d025d3c9db15f22f9a624c927158631225dcc1310f7a1d7257fc98713c227745b98aff17720e02526c3f109f1301658e804e96f32da44e74a6d95b629b2590ca4709522c84135817094b72c6435f49d993b2165c4d88a6a987f2c641f24a0994120bb433986dd068e053c0b88825148e12a4482890b045a30fc2904bb5976a189c3a081af0942135452d868903ce11845bc839f180a05c25aecb5d0e6d2e164598ba385e2193a479c763127223ca467c41d0eba183c31f48c98a7e094c1df88c9119e232c5d148c9970a2322612c6730dba0d1c6124a2b829a29160e28bf397e602b41738a4504e228ac1e28a4d09cd282653c85350e81262e1738398976b1d045da8b58947716dc03e8a8989062716224856b138929e609988d791ae29e45a68a88949b2d3415648d7978229e24e2c03b0c4e29d25c5cb8b0c4e12844cf824894cb29940b84b8b971605c251bc5df146e0f5252dcb7704912d5e5ab89c514b52d5e4ce824894cb0f3c5324a5b971605c2514ca5b145131764bd898318b931066208b5711ae232c5cf4c4191a6299c4294b9f910229a2533ca67173e02f43dd82f4973f2e7c39d870b01792e7e00087d105e9299e5338b9f000213fc17a4b9f8e760b3c05e4a67817a052417a4c3f8056194a60dcb410471291e5bb81e7133e26742d2886f0f66291c4294b9b95a2096c21f4be7963a1472536cb2d13c627740878b050dd129161e28a4514da1df25c0c53505d92d364c1898112fa2d3252eca5d04592d1658981f694932b24072893903992d660b883cf16b22d145244a7d867a0f0a5c6c93915920cf434b81cd171a0d6a634c63d15d6207a5a4c9670ef611e25e8c86f09c1317e415861f12652f26026834111022d0a5d2c4c9081d315658c84dc94971b4c43e4c138c7e1d725d0c92703a12f6e5ed828094f3139c1e282e7015a07140a682650042140c3c086bb0c9a09242e88a79079211742798587067d232606883bf0e9e1e744648a2897ef25545a6cb4d17bf295c5a74a3797be28da5e2cbc509ed2a361bb864b0e0a2a32590c2d90ca608b2633c96701a92d1e4ed8b1d0e552d464f089dd141a14ec3624a77930629dc5a8828094e706bc26a4a75971605c25bcc9bd13760b645bc8a750f6608b4523865314e6214a51ac05515521c0a515ca1f1436081c5158b4714692ed60648bb496ab0fc41804c4f874e2bb43fd4921963a2b244908925098523ce58e8ac911e531265388841039523ce3a88abf09852d7e5e58b5f14d52dd617e8b7514d5305660a81a8986f30dc318891b06b22c540b88c6d01221c3c3ae863f10fa1b4c3f786c7051615ec46e8b0b152a241c46688f312f225ec62489bb143e2f04429864b09ce0f141738c4f015a00dc0e28b5512f62f0427383c505ce25e4483823b18ce0cfc27983c90ba2193459082ea96ab2d543a089bb17ee09ac27b805302360e7c230868909aa2cc436583370cde2e846098a4a97ef2cc4480852114ea17640f3883516ee) (q (ReplayFast.packedGroup 6 0x381452782191c2203645478e07082230b2702c85f143e286c7024e1f9c26300a70ec4d51c31384e7098b529c37291c70b8b5a9c33291c5ad8c3d178a385e5f489011b7d385661d8a391c2725e45a74e11913e35146778e0f920234fa706c9431855382e4f089dd1c1310444e74e0791ee210c6664e059c0a356c6af892d12722a9c666884316c9381642f8e050ffa217c47b8843199a2f545578aa7132635745a7892f1ba62d2a702cb65127203946ae8b4f15522a9c5a5809f199a380e4988cdc9c0324e43b18d5a9bff1ff442f8bd50a6e24945a78d5b1abe2d2c4978aa919b937f65a78b4a9bf725a46154df993ea27c46f64c6f93be277463c83eb18dd2d8e5b18c749bef20545ea4df5978a3522470c8e1195d37ce4cf8b77133232b646488cd11a2234c6564df19a9230f45e24def92aa30845174ded92aa24ae6108bb09b3b27d46ce4de79966242c48489a7146e19ec4cf89991bce23c44768b65195e03ec21e8c4511ce093c306892a9bd7303c5858bca9bcf269c51b861b087a379c6224de9978a29ce6598a73187936666cc8bf89bcf0f8c4a48a549bcb17fc6574de3927603ec52a4da19bbe27d44f88da09bc3377c4fa8d3911ad377e53a8a4b1476304c6cc4ddd996a27d46194d4d9416017c6a64ddb94f22f146c44c7b93c6277c63d4dd993da2ec26c6cd8d121a241c69f8a6098bb317452b84e69baf2d342734dd59286251c5958bfe9a1b22040268a671a19374e2be8cdc9ba310dc6a94dcf93e630826e6c907121a2fa452e4dcb86363562595ca4f187933d65508a1505e2087404e4c97943632ea596cbbd165a325c1d282bf19ea2caa64bcbbd165a0e9464b4dc997d229726e3cd4914c1371660e8c089b8714dc5f64dc196ca35fc0388c5e9b7f35245c14dbd92d2334a6ddc3c106b236da6dcc903121236de69f8b829b6735246d94db59402351c4808a5c9b6729846d58cec9b6332c444f8d3f1202350a6d7c8cd11a236b64408c4a9b5724045f44a3b949628ec6098da999662ed26d3c77b1ae52e562888b949b4b2b5c6b94a3394660d146424da380fe328252cc44114b136864aa8d9f9a722eea6cecc211a6d366e5bf8bb29b3332cc5904cb7981228c65188983130225f465b8c1d143228745d64d9792a625344b4842a9b2b241c6a38a5c964306bc4e384d5179a2c826c9ca4719d536464838a5d1b1a243469f8b83148e2fac5f484d51799362e5e28beb1b15363e4c0897d133728e461d8a17169d2f465e8899b0b1a169409d499b932e266c5344d8d970230926c5c4d518792d0e69f8cee9ad320bc6b44b21920e2c82487cd4917052446488890f14ce072c5a14a31930225f42208a309b1336244868be89b13241c52e4c2f96461e546174b43910201345a14caf809a10243ce8853065e32ba656c04d08121e742c6803f1959361e5648b1d0636130a494c9290c66149442c4be3953e132445a8be29b0b2a8426486050b592a2e4c38119105a2a2a6c1caa101621e4c2d64d81925202c40ba88589aff24a42b283a110b135f654f84d10bda2f8a6bdc92909a219d442c4d79930e1ad41eb8a8a9aef285435a865b013935d654f818917c535ce54f817917c535c6494823510b135be47485a111f135b64c38089151535ae4c3856315152e46507802d17212e6e5638b9a9803261c29d8c009ad326d458880f69acf26d458885689acb2cec2004a71924e29c25bdc947163a2dea6b1cb1f0e8535864a68b330e3d357e5648b1d0c2135765648b1d009d356e5648b1d068535665648b1d0399355e5648b1d0985355658b848e9aa72c744ed845e9aa32c744ed87f09a9f2c6c0e348ff96760c32592c9e1164a27ac3324b2b965623fc42e4c4b809a10243ce85a5195d2b7654d86b50c4a2b72514c8810f3a203c514495992b204643d58c4a9a9b25641f884d31895352e4ac86b50c46312a53cc741031629e429a85f297031d0453c8b8097a70bac5e9834708752fa60b88be90a4128065008170984b30940b84d4982e209ac16c4d4782e20f3c2274d45845a19bc28583ec94c308b4337865314c1350e116850b0209300e60182809a830a0416e8288945f0c9c01b869b0e51262e19382ad145e262a4e2c327006e28bc2f44bb197620c9a5ddcbbb064d2fc6156803717e20e625eec2ad078a262a5fccbf9055928ee51d829b05592a2654481f9026129160988a4517b928ae515855503bd31960ef8c6513892fae1248beb01f134fe0158520975b2eb41bb4a399472023a5f9cbf30976107269ec60f083930ce3be8c3303553026604877c9a771df402180729a731edc0d54c21984206aa69bc037078a17a246bc0370eae1ca2527c8d7149d255e319885112ad24ce31984cf126534d6319834e9a6718cc1ad4d318c661b7a558c4c906122ac2697c4c903a534b626480609a5713240404a2382321b9c51149f9823211b44fc4d29823215fa693c119118934961f8856701e92b661f8866315b1348e1f882bc9a430fc41c048d585e214f446a4d1f85e2029456c4d1d85e207d268dc2f104193466058874b1561345e05881291265345605888549a2702c42ca4d1190461e9c4994b95904610645ca4d0f9046163a4dfc46b08b626fa686c46b02d22b62685c46b0d61342623581589a0f11ac3e94d0588d621ca519c311003a28ca681c31107be) (ReplayFast.packedGroup 6 0x37826f5cde913ee377c6ee8c1d1c5639344808903120e38945948b311c7229d4523899f13c627745bb8e1b1a7e2f146588e35119223bc6f58cab149e38626f5c1af176a28b45fc87e11c222a3c6668b331bd639243ba8e4717ae19745444b4d996606ba6f4ce251662314c727cbc11652267c4ce8deb197538ae7158da1178a386a715ce2b035e135470d8c3d178938ae72689071c5638947278de91bc2161c19f8b4d13ee377c6ee8c1d16522cc471c8a4713be278c4f089dd1966304c5fc89e51436287c52c885f185a2a9c4a38d5c985b381c4a28c2d013203645418e11020631d26f4ce2b1c7a304c6f48e1a9c9f2d344fb8ddf1bba307470e8e1b157e2f1471a885f128e3572715ce2b18a5387671c8e1d148d2d367268b4d1c4a393c0d784d51c3630f45e24e5591de2f1471a8e531c92391a729cb3308e6333454b8a889beb32c461e8df49c9f24044818907166238e44cf8b771966304c5fc89e51a7e32c44648e519652277c4ee8153128a02645418b0b18e92d366298bc11c4a2ca459889df133e26744ee8cbb181e2c2c63a4e31966611cc6668a97177139264ef89dd1c9139365238dbf178a39346d08e31169a314c2c3833f17c236447128e4d148e36fc5e28da11c622d347288e4d148e36fc5e28da11c62059c5278e4e9ca337847288b4d18a6161c19f8a4716522cc471c889f13c6278470c8bf9149e27945da82191a8a036427d8c2c9ca3304c65981af09aa30f25a6ca471b7e2f146d08e39113e27dc5a68bc1134e30f45428c031a7a2cac26a833f169e08640b381af12f235146598b5318262fe46ce80d916a32d445dc4e4f948e36fc61e8bc49c6338c45238dbf178a27dc6ef8ddd183a38d442f8e391706389469f8e4f1c72291c4fb8dbf178a377c6ee8c1d1c6a217c44f8e4d0a1e351455f89471ab9393e6f08e0109f62d92539cb6f0c2538c671c889f1c9a291c7128b291662277c4cf899d13ba2f047188d45020632ec6078c749b4336846fc8e3d182629ca655ccb31826161c19f8be116520c746c88bf913ca279c6558deb0989392672480989c9703646164e4d9c72227c6a18a471b7e39347258c530b0e0cfc5f08df31c4a2ca45988cb3182636445fc8b0b13ca2f2c14b8b6f02a62512726c1af09aa30f45e24e4b9c4a2ca4598899f133a2f0465d8c0f16162f2a724ca83161631d2723c9e113ba273a4a2c9e113ba273a716c9f71bbe37747168c1d1be62514470861b1c6a2f1470d4e4593ee377c6ee8c1d178a38d442f8a411c872af45e94e419c72227c6a18a471b7e2e0c69f8bd31c7f242c484899f133206dc1458cae9c7b2d345e08bf89c772f0458589df133e26744ee8cbb181e1e8c63a4e3997023092712ce251c36291c5048b81184a227c71c8b81184a27dc6ef8ddd1c4a38b460e8bc51c6a186c4808d3f196237cc4a488e09c732e0c6a18d3f1be6242471381cb05162f4a71bca47133e26643f08d3f1c2224244858de58d8e3792713cb81036e2f4a71acddf1bba28dc51889a7187a314c26a81af1966304c5fc8a1b143e2962716c9831b4237e45e08bf9182632cc0d784d5187a2f1470d48e191de2414481899f1332295453788e09c4b38945a68bc11c5a37e45fc8c13196606bc26a8c3d178a386a716ce25134e2e046128bc1150a0cfc5a68a4713ee38b45a98e1b178a30f426a81af1966304c5fc8e351c4a2d345e08e1b178a30f426a81af1966304c5fc8b81184a291c7188e271c4a2f044d389f71c5a2d4c6018a57169e386c5e28c3d09aa06bc6598a85067e28dc3fe885f16a22ee405f8bd51326251c6ad4e35965608640b38e111b3a03645a88bb89c6724e40728d5a96a326c459889e313ba14ec5eb87751a4210445a84e31934e28dc42f8abf128e3012717c99f133a27844ee8b731a4232ea716c9f71c4a269c6018bc1169a25e45a78e2b1a7a2f1470d4d3d97023094542833f1662291c4fb899f133a30f459584d50432059c0d78cbf1c2232cc6938c1317f2367406c888f00ee2ee469e8bdb160a1dac57d8549183538ae4a389a7170228dc42f8d5d157a2f4c70d4e298a2229fa713cd9d1c3b143c7084e259bbe377452389f718a636842c38c1d067e2f847128c530b0e0cfc5f08e1d13ca364470d8bf9178a304c65981af09aa30f2712cde10a1e059c6c88e1b178a2e045958c251c2230f455f84d5035e32cc6098bf91436287c52c885f128e3572711c3891c432b5466e4a7f951e23dc6664c7b87b23222684c96f19b937fe3c68841039538166ae893f187a2ffa70ece1d035e32cc6098c530b0e0cfc5f089f71bbe37746d08c1d1b222fe450d8a1f14b238740d78cb31826314c2c3833f17c236445fc8b81184a287c50d89e71c3227dc6ef8ddd1b4230745988a4713c627744cc8e05170634fc6ff8e1d035e32cc5c08c25148e38145c18d3f10be386c5e28979180e086459583cd16f537fe5a78b4b1bfe293c10c8e1101b2223c03b8bb91a7a342451c4dff90be287c50d8dff1c0215f45b24c079826314c2c3833f17c236445fc8b81184a286c4f389f71bbe37746d08c1d1662291c4f189dd1332384406c888f00ee2ee469e8c3b1a132f5c1ec83231a12301c63d8a7f04de359a702ce1d035e32cc6098c530b0e0cfc5f08d9117f22e046128e1913ee377c6ee8da1183a2cc452389e313c2))) (q (ReplayFast.packedGroup 6 0x1a346224da99bbe37744fb8e1b178a368460e8e3510be251c6d48abf1ab936a66d48e1b178a2d346268e1d1bc238b45c08e1b178a27dc6ef8ddd1b42307471a885f14822af45e94bdf813e259c66e4b6996d2290a6d4ce2d120a24044818a4716b62e046d48dff17a62fa2717c411148524c655f8d5c9b53314c6d48b65127a269c51b885f13ee37e46018e2d189a386c70e8b51178a36745958a411c66356c5548aa701ca33345a7893119ba295a6d4cc53134e28dc4fb8df9178238b46268da9151e38a47038b531c5e36726d4ce1b178a314c4d38a3710be38b46268e1d16a236745958e07154e2902632cc65188a36a2497c85f1c0e2abc5538d5d1abe24bc4c98dd39ba62f7a5a8ce39148e08647084de98a22295a716ce2d1c32291c6df8e391706313469f889f043235146f48b8117a537a648589091bfd38b67168a471b7e2f145a68de91bc22e0c5a889f71bbe37746d08c1d1c6a1ff442f8e391a7e38045bd8b65124a13ec6144de9989a291c6df8e1d1c722e0c69f890b121237fc5c08bd29b3335246774c658b0e0cfc53a8c65188a3662716cc4d1c72227c5238c531bf2269c51b885f1c5a37a45c18d45124613ec62989a7146e217c6268d9d1bd62afc4a38d5c92472d944918e391bd623cc69f49239b3a31344d88b29134e28dc3fe81d517822d4471c89f7133e26744f089dd197634fc69089cf0f162ccc49a8a0d16a633745f68aa9124537a67168e39113e291c6f48dbf170635145e28c3d09aa06bc6598c4d13622d9462989a7146e1ff442f8bc1150a0cfc4fb8b511c72277c4cf899d13c2277465d8cbf1a7e348452688f31bd6367469e8c4500fe16fc654878b0e4e28345114e4192722afc6ae4d3d849e30a26f4cc53134e28dc3fe8df913ee300c6268b511c72291c6f481671706367469e8d3e9bd338b462989a7146e217c71c889f148e36fc6a28bc516562afc6f44e2d98a6269c51b87fd10be2f04542833f1bf227dc6018c4d16a238e4523899f133a143c10c81031c3636745c18cbb178a34fc5aa8c3d165613540d78e0119662d944d889d51a7a2ca42488a4300fe311269ecc2918a214dc69e4c4d989a241448089031c72291c69f8cb11be638b47208b651c7231344808d3f196237cc49d8a4716b62fa45e289f71bbe37746d08c1d1c6a186c4708c6b18621f8465581af09aa30f2618ce4116ca38e462689011a7e32c46f9893b148e2d6c5f48bc513ee377c6ee8da1183a38d430d88e118d6267c4ce8c311c822d9471c8c4d120234fc6588df31276291c5ad8be9178a27dc6ef8ddd1b42307471a861b11c22ca44838c6b09e239544838c1317f239445da4e5599662ed45fc8e54986330c46558495176a33a2716cde51c2131366498df31c72291c5c18d3f1212242c6268a471b7e2f146358e39170634fc7168e41192637cc3f08e27195606bc26a8c3c989b37947084e2796ca2f144fb8ddf1bba368460e8e350c3624244858de311da389c0e54e2d9c3238e45238dbf170634fc7208b65178a27dc6ef8ddd1b42307471a885f1c0138de54b865d1999390672089051202240c6358e39148e2d6c69f8be919622f146f98b4d1c6e39044808a4716b62fa471c8d3f196237cc482890318d638b46268bc5169a1f1c6f084f11ca206bc26a8c3c989b37947084e379c3238dc3e38de10fc237947084e379202291c5ad8be9178a27dc6ef8ddd1b42307471a861b1c7234fc658894911c139464838cb318262fe44f28e509bcf0fd45de4e419702324c7208df29c33293c70c4b4d9c7a2d3461e4c939c72227c6a14c6b98d6324c6f38e371be623bc594890118a62f04542833f134e28dc5238b5b133e26745f48cbb1a022f1469081a3187a13540d78cb3128a2ccc7188ccd189a393c54b8795177138de4808e391a7e32c2635cde7192631ac0a98df298d7240471c8d3f196126665478e069bcf324c6f38c93120238e46f98d3f1961379e4808c53134e28dc30d8e391a7e32c44a488e09927324c6ce8b511c72227c5238b831a8637cc2e18c531c362f1461e84d5035e38e469f8bc1133a267c65d8c0f150a0cfc4d38a370c36379c71c89991a7d379e5b2893b1bc624c45858de71c6e31aa5c2cb85191d248e4918aaf14a1266662989a7146e1ff44fb8df91332300a71bcc53134e28dc39c8b39185526664cc8537169e295c2be8c509333314c4d38a370ffa30a26f2c99f13323792649cc931c72227c5238e1b1706350c5e28df31c6e2caa722cdf917023912719c09f1086295c5b28e33169d324e58e8c531782267c4ce8c931a02068c6184d3d969e15f452b4c93963a314c5e0899f133a34040d18c9309e238ec6294e2b958235726f4c9471ab92d4670d8b511b422f125a8cb511bd238ac6f54b5193ee377c6ee8c1d1c362f1471a8b511a7a161c19f8de91c5639344838e2516522cc471c8a4713c627846598c131c322fe471e8a4f13ca378410c8c071c2238a47254b51835e135461e4d3d9bd238ac72689071c72291c4fb8c531bf22f044d38a8518060cfc6f58d9d1c362f1461e8d3d165613545a78219035e25e47088cb316a603645a84deb82ce2cac5e28e1a9bd337a46d08bc51c3537a67268e251bd237ac70d8bc51202240c71c899f16ee34fc65888c9195606bc26a8c3c969b304c5a684d4995732cc6098e3d0b86) (q (ReplayFast.packedGroup 6 0x32cc49183d91b3a2f04542833f1c72227c678896918a6269c51b8739170227d44f88949185630845e983dd176133c66f98d43108638dc53f8cf09adb2f6c71d89e316a631445068b3307ea35b26e9ca471a9236fc65888e09c4f25a46298df91b3a27dc4d38c03146e1ce442f89471c4e357453d8aa91322374a6b6cd6d16122ee2654cd431be52ea662989a713ee37e451b8d9d12622d9471d8b5319662f04542833f148e35246df8e071c6e2a3c5dc8c0119dd24be3fe8843125e2f52498cd9d18a62f04542833f189a302c4988b2917522dc42ae8c45196606bc72a4b71936227546298bc113ee277c4f0807f16e2328450685f116ce331c5b6872719512ea64988d9d1c72227c2e18df31962350c4808d3e9263314c4d38a370e7227dc6fc89f513e224f44988c0b175238cc491821518a636744d38a370ffa2bec6668b3118a22ccc7054ccd872624f46298df9134e28dc39c8ccd14ae259c6158b3918dd24c64988bda9c67319c5958bc51c352ea6629893d1bf227dc4d38a370e7227d44f88ba9189a38cc6298c67149e274c5e0899f133a2bec5f38ce90bd52ea64988bda93c732cc51b89f713c62cc43ac8bb917522ccc29d8b5312ce26fa666c00518a6269c51b873913ee37e46018bc1169e331c19e8b0117262ce46234c67927a314c4d38a370e7227dc6fc8c031c4e03940ab8b4f18ce295a498cc21176225943bd8c2a9cab135461e8bc51c3533c672a8cf09c67314c4d38a370c36291c6fa8c3d18d62f146df4bb59b3a314c4d38a3710be186c4fb8df918062ed46358df5149e24e47138e33126203945548aa7169e33347018a56976b314c4d38a3710be38e45238dbf17062f145958e011a7d37a65808d789cab29b45dc493198a6269c51b885f12723572718c57d19b929466598e39113e291c03b87591a8a30045dc4e2798a6269c51b885f1ab538ae69f8cb09c7715f44b789be9b3b314c4d38a3710be27dc6fc8d9d1c7636a47288bdb1c562cac5e28e1a9ca3394460149bf959a337271dce3b1b3a314c5e08a85067e269c51b89bf1c4e2d9471b8a511c62314c4d38a371bf227dc3038bdb12622d4c5848afe9c632ee465981af09aa30f45e28e1a94a3389c5b28c531c76269c51b861b14a2314c4d38a371c76389c5b28e3711ee26fc6ce8bc1150a0cfc6fc89f71c622ee43038bdb124624c45a98a0d1ca924c64b485111a7b2b3466e4e27937e314c6ce89a7146e217c4fb8df9189a29d45238e2713620a844ea8d3d126231347138d9d054226c44ea8d3d18a624f44d38a3710be27dc6fc8c031c362f145958de9176924c665981af09aa28b461e89311c562f145ed8d49052633ba713c9bf1c7636747138c531b3a393c60a89a713ee37e44f089dd1862314c6ce8e4f182a2f04542833f134e28dc4f089dd12ce248c10a89cf166611cc5dc8ad519b930c65a983bb139e248c10a4e27996606bc26a8c3d178a35243658e269bd3314c4b389bf1c7636744d38a3710be2f04542833f13ee37e47158bdb1aba181c5548bb9043e3372727c9bf18a638ec6ce8bc1150a0cfc4fb8df9134e300c51b8c4d148e27844ee8e371c9e37a461889d717ee2f6c57d860705262f9c5dc8009196634840d78b7309aa2d4c61e8e29178a36624dfc9bf1b3a393415089b118a62f04626899f133a275469e8e1b19762f145aa8b2b14d60ad45a149bf96ca26fc65981af09aa30f45e28e1a9c4b2d9c2064de991ee24f442f8d5d1ab62a9c0728ccd1bd22d3a726cc531c76269c51b861b1c9a38945118c531c7624046ce8bc1150a0cfc4d38a37189a38e460a8a731c6223bc6f98d3f1961389665981af09aa30f45e28e1a9c9b2d944df8a51996606bc26a8df511c337cc4a4815311c126fe62989a7146e38ec71b88f71b3a2f04542833f133e278c4ce89dd1c622ee45eb89bf07b129ce4f089dd14e6273a60ac7a31b39288e6298e3b1b3a269c51b861b144637d426a81af19661e8c60a4e4f98a6269c51b8e3b1c6e367430d8bc1150a0cfc5238e4f066e3672727cbb9196606bc26a8df5187a31ac5e281970d96352453f8cee9c4f24144818a47196233bc6f28df2982b269c51b8e3711ee2f04542833f189a278c4ee8e31182a2ee2728c25d03de384a5daca571ab603945a74e55961235b2618cd9d18a62f04542833f14ea28b40d78cb3066e2ee260acc7f182a2f5a511cdf302a631aa71bc8f71c6d31ae6f9893b11c237ca71dcd9d1bf2314c4fb89a7148e38ec6df8bc518d636a45118b2a98d7314c5238dbf178a2f0462689f7133e26744f089dd13aa288c5958923042a2dcc66384371aa233a42f54a23948e36fc62989a7146e217c5c089471aba2af45e94d3d98a62f044cf899d197632fc5aa8b6b19420f1c6a84bf792d2314c4d38a370e7227d44f8893d18422ec43bd8acf1ae630ac5fe8725067a33745fb4a4d8ef624aa5a1cc53134e28dc42f8e39148e24c47008b429bd702346154e3b9c72227c5238e3b1b7e350c6f98b810cb22f4a71dcd9d1c72227c5238d4518a61b2c71d4da99b52300a491cc531782267c4ce89be96a3274c5f34da986c210bc7094931928e24c2715c9471c5529ce5398c7e9c5b06bc5164c4d989a38b448189051702386c6d48e1916a237fc5e94925987a13540d78cb318262fe450d8a1f1bf9387659485bf1852) (ReplayFast.packedGroup 6 0x12044d28c729be724044e38df294b7167c52d49b993a62be40fd859f168e26e45a24d77954235da6cdcd9b1c7138665c38e389a8f2d6c6cd8d469be72e1c5004caf910232ba6c3cab71b0d296e1638a5a945f235c2738d3913da28ba654c27d19fd34fe4b8897719ad38e66a38a5c9bdf2af45ff4daf9b5e2e225e8cdaf17a136565c38d949bbf377c4fa89f11bdd383e7078a571c72291c69f8a571c72227c4808477195134fe69f8cb1170615046f94e0f9c1e37cc52b8e39148e2d6c70c8e0f1be62e0470d8e3f17a5386669f8be919de2e0c5c08903120a0d6470c8af9186e072c0db8bd29b4325b46b94a5794ae36845e28e1a98a725b46d24a5794ae38e45238c5313ee386c5c08dff1c36295c62989f7170226c449889d7189a38e444f8a47133e26744808bd31c6a325c6a24dff9a7e2e0c481890517a637fc4d8893113ae31344cf899d192d37fe6ff8e10992f2be415a8c9693ef104452b4c9794d62d5464b800913622d9449889d7189a27dc4f089dd182e2d1c1e38cc5194227945bc4c5398a6249470d8bc5169a319427d8de098cb386c6298b81124a2ca44988a5713ae313471c8a470ed231945e58e1117a638d469f8b83120624146ff4e35921624246ff4bcb856a1b2c5e5839316ce01fc64f4b7593ae2e9c15a8b74924b27dc6ef8ddd183a249471a8bc51c3528d651a898d1725249671c8a47124a295c62989f71bbe377460e8aed148e38e42c3833f17c2364470d8bc513622bfc3fe893113ae31344218e07155e29fc6288a9b18ca3844598807f15f20ad46388a87194124965c18d3f14ae314c4fb8ddf1bba30745768587067e2f846c88e1b178a26c457f87fd1262275c6268b0b16be2cc46288c290afa14dc4924aff8822295a557c9690ffa210c7038bd5155e1a3466e89249c1b2b2c6694e2795e6389a576cc531c362f145a68de11262295c4eb8c4d13620a844b48aed00122d545858a6a95db27dc70d8ddf1bba2e0439c8931183a2bb42d58361085e383470a4aed970224c452b89d713ee377c6ee8c1d189a35445f3843715da2bec57f8bd31c2a250c0468c2a9c1b2f4c0468e0c94af295c7158c531c1e37cc59b8e1b19562f140d784d5187938ae4fb8ddf1bba307471c8a471c1e37cc71589f71bbe377460e8db71c72186c4708b811c36383c6f98e3f17a5238669f88e09b6f38d45e28e1a9c572d9470d8e2b170223bc5c18d3f1c7e2f4a632c587067e3192715ce0f1be638e45238e1b178a38d430d8e2b1bc636da649c33d14f5295e6298a571bc22d345e28e1a94af27dc6ef8ddd183a295c6298e0f1be6324c5948587067e2f8471c8a4713c227745268e0f1be6054c6494a4d9b22099c5268903120224147298d3f139e02645418b0b1bca31d46774a4d9702386c7078e39148e2e0c69f8e3f17a5295e71a8bc51c35324e6498b6513ee377c6ee8c1d14ae383c6f98e39148e186c7158b831b7e34fc5c08e3f17a5295e71a8bc51c35324e4fb8ddf1bba30746498e0f1be638e430d8e1b1702238469f8e3f17a5324e71a8bc51c35383e71c8cb11c1e324a635caa51546334a715ce39120238ac6354e21946e38845a94931926236845e28e1a99c325bc6704a6d9a1e3342498c9f71bbe377460e893110be38644a38e1b1702357455e8bd2926338d45e28e1a972b144447b8aa9154e2e546684d9f87ba367a6cecc7117b20f62729c9e517f2394a542c9471ab931d64ef89dd0f461b2c63a4df9927e2af46024c53989a27dc6298df91782269c542833f1b3a24c45368e1317b6295c5b28a4d1652170c2ae8dd31be62dc46228cb3035e135461e8bc51c35374e71c889f1962350c4808d3e9cab2b345ef4e2783f62d1a526c9f513e229344b28c211761293649e8c53134e28dc39c89f513e229346154a5798a6269c4fb8df9126229b47098bdb1b3a28dc39c87fd180627d44f8896909f638ec52b8b4f18422ec43bd8acf1b4e2e4c34c898f17a9384e601854909d6384a470ca47196223845c14a6d9b3a314c5e08a85067e31345368e271caa06bc6598dd31c4e2d946338b2b178a386a713cd9d09f6389c5958bc51c3529b66ce8c53134e28dc42f8b811c72227c53685c31be632c46a18df51a92293c7218a4094db29b45da8b6494db367471c889f14da1f1c6f98cb11a8639146fa4a6d9c362f147138b2a9ba72ca42ae8b71188924c66ce893116ca13ec6e94e459a9239145274dd392622d946ce8c53134e28dc3fe8bc1150a0cfc6fc89f7180627844ee8dd3136229b45ed8e3b14ae2d4c5a78a0d1c362f1461e892309aa08541ec81af1966278c6288e1d16661b12536cdd314da275c6298bc1189a267c4ce8afb17ce33a42f54a6d92622d946ce8c53134e28dc3fe885f17822a1419f89f71bf2300c5368bdb1c76295c5a98b4f14ea2f1461e8b2b09aa2b0449781af1abe29444c98c2894eb314c6fc89f7134e300c6ce8a6d17b624c45b28a3714ea291c6df8ba9125e38b2536c93116ca36746298bc1150a0cfc4fb8df9134e28dc53a8a471c4e28b459581af178a32cc6a48dbf1c0e210c71b8a7f155e2ee46778bdf160a29b45a980ef141a14ec5454dd392622d946ce8c53134e28dc3fe861b17822a1419f8df913ee374c5e28c3d124613541ec81af196635b462989a7146e186c4988b651ba62f1461e84d5035e))))) (q (q (q (ReplayFast.packedGroup 6 0x2fac26a8b59187a2f145ff88411b6529be52e8bcd17d1378e6f18a5517d229bc52e4a8d98162a8269dc4b3160a321a6fbcc13196637cc4e38d9a996b32d42c3833f17c22fac26a8df71a762a344ac8cf91bee24045008bb3120e161c19f8be117d6135454a8aa111ea37cc61e8b7f1966304c4ea8bf917fe27944f38e3d13aa241c6098bf913ce279468789d50c5a26c43558c9d031e2dac5d38907182634a45fc4e3d945a38f461e8bc5120228044218a5b14da270a71ecd0f1c7934ee6f98cb31826268c6a74cb593ee304c6598b57171628bc5d6cdaf173d2a3667c89590a1e086458a8df7120228045d98907152a161c19f8be117d6135455088f51be630f45bf8cb3145a304c5fc8e3d10862e742058bff13872af47024cf99bee161c19f8be117d613544808a01187a2f146d9884117fd37de2c3833f17c236444ac8df71966304c67c8587067e2f845f584d51346353c5fc89e513ce27544e18d0f19f225646fb8cb31826161c19f8be117d613544d18d4f17f22d645468bad187a1aac4d889d5138618b464e818f16d629745e28be91442292c65a8d3b1a82286c5c38aa11c7a26945e28a5b126126965168ba71a531aac4d889d50c5a32740c78d29001e2a0c5408b671442286c2088c61167a1e42630c58118c231a466189a50a0231ca4e1c587067e2f845f584d5187a2f146d98b590b0e0cfc5f08beb09aa30f44208bfe951b292c4c18a8d17f1343e31686cb1a1d2eb66058aa09a1f02dc63e8e25193d33e66fb8cb31826161c19f8be117d613545c38a4b196a2a844ac8b1519f2343c10c8d910a1e28b471c8a5d17f238f450d8a21151a30f45e28d3b17d224c46a04d0f8b0e0cfc5f08beb09aa30f45e28db316b2135461e884117fd24c66f78931127e2ffa498c9311a1e2eb26a7c587067e2f846c88bf9137626f46d78a6899f3302c5504df7938e366a498cac911ea2a7446589309a1f2b2447a8a9d1196301429b8d0f1266155c23d8df6926325bc4998d5c9b0f1aac5214c9f8d56327a4acc9591b0e256448289010b0e0cfc5f08a0117d613544d18c3d12622f426c3cdf3196627dc609493185162ffa4acc9591966304c4fb88cb0b0e0cfc5f08beb09aa268c5e88b59187a0a2c5ff4ae78d9631f25f2ccb317ca2ee24acc9c71b3524ce08b829f1afe24ca517c9c71a8d2e461f18a54982f2be460b4aa1954232cc6098b91170e2d942c3833f17c228bc4dd89bd13ca27ac50f8a2116b22ecc4fb88cb17d613544d18c3d1b5e29a44ac8ae715f22bd45ff8a2d172e24dc1458bd113aa26c431686ab1262217c6c38b15193a10442f888bb001e33e45b78a831a9e12ac4e18ae892632f845f584d516b22ecc5108a1f143627ac4f28cb31826292c52c8a8d183a30244984959945e26f44dd8aa11966304c2c3833f17c22fac26a89a31b5e29a461e89f711962d645108a1f143627ac4f28b91170e25645e88a5f024633ec35589b113aa2c2c5f584d5187a2d645108a1f143627ac4f28b65043232744dc8bff1176003c0c78ab90fb224dc5b78a8316d634a45d08be7167210444e7853119d609f463986cb1b2533ee5168bff16ca24e4564885f024636bc53486ab1362275446c8b0b153a2af42088a430be222ec007818f16aa2f0c67c8cfb16de273c2558531126a270c4e68ceb19a632a40d380ed0b3e2e846ab8d4f19ea2ce458a8e3e94bf2a846598c13145e161c19f8be117d613544d189f7119625645e889bd137636bc5348c3d16b22ecc5108a1f143627ac4f28b91170e292c52c8a8d183a302452f8b651966304c5258a8d1442286c50f8a5916161aac49e8c1d181226c44ea88dd187a2d644f589e5043232744dc8bff1176003c55c87d916de2a042088c63139e12ac5dc8531126a2eec56b83dd1742344c6ba4a5f945a24c45ff4c599276296439c85c318562e4c4b38965067a31626ffcab91bfd309e3658c2714be3062626c2b513aa2e644fe493196ca24f435589b113aa23745858cb31826292c55e8411148617c445d8b6f139e12ac2988247126a33ac5dd8bb919522b5c1ee859f1afa2e5c08e8dff8fb22e824accaa11966304c2c3833f17c227dc5f584d5187a2d641458bfe94b707a412a8dc895c70f041ac8dc8951b287c50d8c3392f625fc5468c329373274c5ac8bb3172e2e6471389b911662b8c5d18a5a986732d44aa8c331812256246ac6950c623722517caa11966304c2c3833f17c233045fc4b91954232cc60989f70b0e0cfc5f08b9117d613545e68db29c7b287c50d8a5911af292c46b8a211c7a302460e8955145d272e5318c8693ef161c19f8be119822fe44dd89bd173e36bc4d18beb09a936be6d788d3171133066c48bc5187a2fac26a4b918b0e0cfc5f08beb09aa21045ac8c3d17fd268e5ad89a3120230f45e28be89a2b356468a8d74934730f45e2890e92b327b45dd4b87970e2d62654c88b19512a866f989c71b352d1e10c8b47193927f64d8821919fe2d1e5aa8af900122d1a67fc41114d5364e2c08b3d0f212ba65e18ae913a2282c6c9888b04fa13a467f89fd154138fe5408a831c7e318c4ac858116de268c4d282d109d230d42988b911b26330422c89cb13ed25665a28a3d12b2364c445827d11a927de59284aa9c7f31c46348aef134626944e884e918e6282c4fe8d9292b3282c29889589543) (q (ReplayFast.packedGroup 6 0x2d3c2ba86c717e605146d94de391022e7c6d78cad196a2f145e98c3d158a13545f586591c221e545228ad1191a09fc5db493b96d232d45e889591782139c46a8d370d961b1c6d948d596ca32d45b48bd10b86235449d88ed1866186c6f14d0b96d232d45e886cb170f1b1c6d948d3978225645ac8bff176e2a565628c3305e62b3c13f8c8c96d337744de8b69178a32d446889bb17122e7c5108bc112b238f460e8c330e72139c5ac8a1f14362a545ff894311a6259464f8e15170e34dc61584fb1a162d92469cbc1176e256264fc8dd1b4d2e1e1fc8b86952b2da45e0895916b22ffc575c3dd176d37be3bd8bb69c13059c5f34b69978225645db8ddd178230f426a8beb08222da452289b11442256471e8b871662307461987390476139c50f8a1b13d6279c4b28ad71c1226f44dd8dee9c13369c6b98e1507ba0fe469b8e091102137c54c8aeb177a2d9436489d50d5624f45a58a43169e17c46498b6d0aba2a545154e09970226f44dd8a691b5e2f4c65a4b69978225645c384e716d237747048a211782256471e8b871662307461982f30e72139c50f8a1b13d627944de89bb193e12cc5c34c9f9c2a327c68f809911a6273c50584fb1c762ec45a5877b146a2d3a5b4c3371a6d327e4d88c3313d627944408c9f1b4e0bfc5b44c9f97822edc4ac4e09825e2e1a575c2ff15320fd456b8bbc970f2cf45c34de79532002c56887591bcd2e1e5e08959170e2eda6f7c18d1bde220468f8098970f2e044b28b87186626f44dd841115d62f044ac8c5b1a7210447048501193e13144b28b8718662d645d989e713ca22046518d0518322c542878b2116c60f746a78a45031a3692651ce091782256462d8d390a02137c208827d18e60e4c3688b6d16ce327c14885f713622e1c2738a1f143634dc65184111782256462d8d3912ca30cc39c812316b22ecc4f589e707a61abc5028b27138226c43fe8be1148a28ac5f9855d0f961d246148b1513aa33fa4e0cbeb09aa30f45cb8bff12860f746ff89c11855328e627860313ae1aac5214aeb94d2347c6d78099196a2f1461e84d517d6291456b8def1ae60f745e94def93d6279458f88b7139d270627d8b64993f26f44dd8c0f15b2137c13e8c729a17259449e873902460f745fe820b04f22e8446c8c6a9c13377450f8a1b14422f044ac8e3d183a38545c38c3313d627944de89bb1c12377450f8a1b14422f044ac8e3d183a38545db8881136230cc4f589e51b4e2c7c17f841116d138265348d1f1b5e026465a8bc5187a13545f58a45176e369c58f88b71c112d2619e8bfc94fb1dec4b2893d18661ce450f8a1b14fa2d246fe4b6989be27543558b69139d27fe60d89ff188d34164f389e5054231f2469c9eb13ca26c43624b639866217c55e8b2c96432e04619885f16b22ffc5e98b2b1b662afc5964b87970e2f044ac8c5b1a7202dc59084df04fa091c5b14b87882225645e084e718b630cc5108a1f143627a44f289bd13762e1c26f89591782139c62d8a21143e286c4698b1f10062ec44ea86ab1b8a34e413e888b189631cc1c98297015234145b38d0b16c2349c64f8a43138237bc4f489e5160a34ec5758adb188e322c651866b154137be6d38e14970f339c56c8cb9052e118c3ba8bd7163e200c5d889f91b8a312c5c38e15160a34ec5758c8b140e2c2c6394e3d92aa2eda5c3cda7186532d670b8b5a9867292c6ee8a21143e286c52c8c3318392a8650284e89b4f25945678da69897287c50d8b390a02385456789651ae5234e4ac8c5b17822d8c13e8d38964327a44f289bd13762b643ba824717ad2d8e4f489e516c62f5a6cacafb0b562f9a6e8c9d31ba12f466208bd098132f744d384e6971734dc4f98c2096af2d5c5c58a691b5e271c6a34ddf92aa377c4e289589bbb292c6ee89591812316a51dcc251b61304e44f8c2597023092525ca4b182632cc51d8b211b29234646888cd1102234c6254bad96ae2e2c5d64a8d9a6a0c126a5cd4b08c533e669380a89b8b25546e24d8b920a362c4874d4f96fe2fac51649a398f21ea463949c5938a34dc5fcc9ed18412b9e4f389e515cd388e4b78e229be7334c0d38ba0965b251c6ae4dcb956e372a608cc11165925662c3833f17c2256450f8df317f22fac26a8c3d178a373260bc9d3182d2e167138af3170937ce6098cb31be6271c6cd4df79636355a517c5cf188d27de5678d74992b284450a8c9492b325644fb8c1319662d5c5c58b9f145e36ba465c96d19a527f64eb89fc92b325644658df70b0e0cfc5f08beb09aa268c6a78cf917a218b45468aa1196a2e1c4e38e3d16b230f435589b113aa37bc64e818f16d6003c5418a8111762d842f88b6d16ce2ffc5e28bb31442286c4f589e913ce279465987390822343c54a8be5167a31846948c45174e28b449f8abd1c6e296c46b8e1512d21da46f54e3790be38dc6ab8cfd14dd37be2c3833f17c22fac6fb8b8712b213544d188cb19f22f4410c8a2d162a353c5468aa1196a271c71e8b59187a1aac4ea8bb313d627a44f389e5136218b442f8411148617c445d8b6d16c22cf454a8be51bde38dc5378cfd1aae24fc5ff4cfd99fa2f0c58d81a1172e167c1638ca911fe206271ec587067e2f846c88bf899f3161c19f8be117d6135467c4a9581e6080421e8ca699f32d6461e828b17fd25662c3833f17c2) (ReplayFast.packedGroup 6 0x361a5c6cce316de2c943624dc5929e25345e7499f933e27cc5148dc512aa2f6c6c78db0945325644f989ed1762262c53b8b129b5f2f446d7828b036e28a25e4ce0f187a2f1470b88d118822f4414581b717912cf658e8b3d17192e164e981fb170932be5338cae9b0725dc6c14d8591fa36126bbc9b71aed2c964d78b24934f267c4d38d389627269c2734c2f962630ba6d1c9d51b452d1e4eb8b4699ff26c467f4b7584322dd2649c93d192538264eb8e0893fb0ad44fe4b9592de2e52495c96719b9372e49c8dca9c4f274c7134dad988236b270bce1716b52fe64f28bf9131527be4ac89ef13e624aa6e7c9e509ce373c5a989a693eb11046ee8bae933b280471c8c3d17fd28064808c3d17fe28024cfcc5b12b3383c4ac49d9958229224efcac11ab1232e54f88ca9c1f277c7074a5782a630aa4efc41113bd23ae47588e919a5277e4ef8b0b14ad34ee4b68d3a94af295c58a89d9133e26745aa8cba93bf27545858a57162a277c4fa89dd13e226c467f8b5f001e2a0c68e8c3507fe326a5b4cb6912aa2f746e78e1f181138365b48bdd181231747068a369b632da46044c25984a36c25f8cb69121a09545f84dd796d2161c5f88dd71a6d262e5b4898a9bbb28c46ee4cbb96d232ea680cb691a012f4e5c08bd2997b2da465e4cc596d23312664cb691991331e5b48cc6997f2da465f4d439826350a674cb6919d127965b48bdc983b30746ee499b92f625fc4cd4a4b91f623f466b4b6996d2383c52589b113aa295c58a89e50822251410a8b67161629aa525ca4b17022da470d8bc113ea27c46dc8d9f17a536e65c08b691c362f4c6128db916d228245238c33024638446a68b2917822da452b8b151c1e13ec6f082b515ce307c63a4e119c22250c6244db9984a2da46dc8a4698a722dc6294d4d9702292c5b489f513e22f0470d8bd318661ce44a189691b3e30aa6cac7e11b2928fe51f8d4c96d32e046ee8b6914422f044ac8e3d183a30cc30d84e716b2287c50d89bd1376327c5ff8bd3187a32d426a88d117122f445f58b9f11da27a470a89491bc62ca43638db315fa30dc52e8be9087a1e8c5158d3707c61a5452a4de3970237745108bc112b238f450f8a1b183a27a470a89bd193e2f4c65a88d113762e245cf8b5917fe30f426a8beb16d22f446f18c5b186623745db8d39189637745028ddd178226f465a88d113762e245cf86c71b662bf461b8a5d17d22374585894911da29a45108e3d183a316c619861b09ce27ac4f38a3d16062ec469c827d195a0e4c3688bd916da31c46408b151342329c5158083172128165e089bd196a23444dd8b89173e1b1c6d98afd186e29745f488dd129223b45348a211c7a307462d8c330c36139c4f589e713ca2edc69c827d195a02a43688c0f1a4e2db42628c8b140a2c9c515808307c6295458a869518fa34da4f4cbc112b227a45db4d3d92ce34f24f4cb8116d2327c5e98cb517a22f044ac8e3d09ce27a43d18d371bde252448a49e99bba2e045e0895918b634e44de8c9f17a632d446889bb17122e7c5ac8bff187a13545f58b6917a2378c5108e3d183a27a44f289cf01322a0c5e38cad163e06345eb49cf970226f464f8bd3196a23444dd8b89173e30cc4e78da6995b26f465a88d113762e24534827d173e30cc62586c718e604e46d949cf93d6279458f82ff139d327e6ee8de314422f044ac8e3d183a287c50d89eb13ca26f44dd8c9f1bc632b446e88d4995b30946f18b69137a26ec5cf8cad1b5e36ec57e89bb137a2e7c6d78cb5178a2f044408b69195a25044ac8c330e72048c5b18cb914f22bac6ff8b6512d2054c6154dbb8cb2384264fce15193e22045cf8ad91a3e36bc3ba8099196a2f1461e84d517d62edc567827f1b7630cc4f489e51b422c7c45b8bd69b772d946dd8ddd14423074594811f14f936ee4e78b1f178225646dd8bb6993f2f044ac8c33193e2eda466c1fb1aa534ee567827f05fe35ca6ddcacf04fe36ea5ebcbd7148923565e0895918b623542808d3891ab23545e089591a762eda46acb69184a23544208e109a772f044ac8c5b1a722da44f489e51a762f0457589589a77235465a8bc5187a13545f58dbb15ae291456d8d3b0eea303c4668a3b137a26ec585828b119229a413e824718f137ee49b8dfe9b7730cc4b28d729a97352c6234b63984a32d45e28941178238f42738aeb122a34dc2d58b2b1b762d8a48acddd144230746198739122a287c50d8c590b8637ec5b24cb9937a26ec6738463197228845c389f9160628ba5c3c6af0a02313a6f1cddd184a287c50d8a211782256471e8c1d1bc638545b48b8711aa234c49d8cac970f37745c08a1f143628845e089591c7a30746f18e1516d226f44dd8bd3196a23445c48bd1173e16045c348d5937a26ec4688b8917a20a2c5cf493b908216047084cad947626f44dd8881195a2e7a469cc25137a26ec32c828b173e16047088dae9bc72e046128b3116d22f044ac8c3305e628ec4de89bb1bc62e045988959186608ec5e084e711a630f426a8beb12762b145638bd31b661b2c69b88d51bce1e54522493b97022f0459888d3187a13544ac893b17822cc44ac8a95176d24ee5e9893b1a162b3c5db4d0b9bba2da465a8bd117822fac5f08b311442256471e8c1d18660bcc11d84e7143e286c6858d371bce38ec5228b4b14a6))) (q (ReplayFast.packedGroup 6 0x2ecc69f8e2512fe37f44ca899719d217ac68c8dae9bfb25545fc833f17c22fac26a899d1b6a2ecc6fe8c5517a1346610c8d189a7f249c4aa8a8315922af469f4c559b5e06dc1458a669bfb25fc57e895517f20cfc5f08beb09aa256c10c89d717ce22cc62b8ba315022efc6fe821918aa2c6c4fe4c5595722554541859912ee25cc62a8b11056a31a26fecb971bfa2e3c5808a030f82331a5c7c8b3177e25fc4ed89ff1bda27ec5c74b4588222dd2501cae5160618646f68a03187d37f64ad8c47189e2c040738cc692f7124c12e8c4e92ff256c60e897f12f615242758dfc9a03256442f88f295c330844f249d195ee039c58349ad935a26a44e84d51886e274c6a84cbb932a265c65d49f393e62fe456fc9f5134d31764f28baf18ba2d3a4c5c5010b9e262c4d34b9d987a25640918bb317fe37ec5cb4be3938e2dfa68cc9d717cd289e6238a27191529666ee833f17c22fac26a8c3d178a36ca4f8cddd067e2f845f584d5187a2f1448189f0950b2a1455e8d3114e1277651b89dd1a7209740f78a589b07143c4c04ce199c2360c68c4e0f9a4e1e7a6e8cafb1ba1272e6728b6113952d2649e8b48982f377419f8be11a9e305a6becacf05fe35f24accc0b13d92e2e5c589589b17383c6c54b579c1e2d5a4e2c9c512b1353e7078d4e9983383c6604d0d9c1e343268fce0f1a3d34de69b895897d7383c5f54cc39c1e330a56cce0f15b1339e7078ce6938f383c4e34c5f91ea237462f8aab17c5305e5d98db49af328346bc4d779aee2bc2717c1ef1bd127b670789ed132e26546ee833f17c22fac26a8c3d178a385c65d8b55133a265c5858daf13aa1aac4d88e2e93db383c6ee833f17c227b460b8d4f176636d260bce0f1bba0cfc5f08beb09aa30f45568e0f182e33446ee833f17c22fac26a8c3d178a29dc5ce4b8f95be2e3a592cb250f15305e7078c17043234446ee833f17c22fac26a8c3d178a29dc5ad8aac971f17ac5c789b7936626dc5784c179c1e28dc6da8bb313a6377419f8be116ca27745f584d51a72110460b8af911660ba45408ae1135234044d989b516162d12570c8b315022be457089b3136a2c2c5a24c17982e389c5d38a5918462e5c275833d127a28e441c8abb17622a0c4b28acf17fa30e4697806e95c3383c00485eb146e274c4ed8ddd067e2f844ee8beb09aa30f469c8ad9135a2b8457789d1141a29645508aac95c3383c6ee833f17c22fac26a8c3d15c210dc5568e0f1bba0cfc5f08beb09aa27f45e44ae19c1e28dc4ed89d300122b644d689a7135617ac57c89dd1a72296450689d115c2348c4598a8112d622cc68d8a81167a35a46b34b3d96162d124b5cb0b18e12a8670784371bba0cfc5f08beb09aa27f45e44d2391662e8c0048d2313a607ec2e28aa1187d27b67078ddd067e2f845f584d5187a27b45564bb18ef62a0a4f6ca3716ca2a1455e89391a622e8404589a71c1e256451b8b1313da2ec46ee833f17c22d9449c89dd17d6135461e8bc514ee34e4220896b12b228dc58989ed17622af45b289dd12de0f7459e496b9696383c55e8a851bba0cfc5f08beb09aa30f45e28d4919622d7c1ee896b14e23452698c3dd15052d6e7078ddd067e2f845f584d5187a2f146a48cb116be0a2c0db8cae99a3383c6ee833f17c22fac26a8c3d178a36ca5cece0f1bba0cfc5f08beb09aa30f45e28d4919622d7c3c68b9c9a2b23746574b3d92ca2cf24b5c96b15a62af41ee8d149a23383c6ee833f17c22fac26a8c3d178a2602667c2551c0123de6be861697df09fc4f74bf992fa2fe26eccdd912b125f64ac897d1bb12a0e4ac8a3715062c4c5d849839c1e260c4aa8c3d17f22fba6a1cd4314c22e0c3c68841188232ba66ac78d173b21046574ddd946e37746d84aad97fe280471c4d338a1e1b2c15a80b713ae2dd45d389a90bd622cc6748a81136a31a26d5cd4919da36ac5304a779206242452e4bef97de135260ec5df13ba3072712ce0f1a9d368e63f8e251b45262e4be89f5131537b66f689589303385c5e8497d8bbe25f44c08a77143228746fe49f58bbe30844f28a77143228744d74bcd979a385a4c4c97f1312301651b8a591a7125e66ad8e0f13220f344bc8b651592301442f829f08162d7c4fa8d33067e25a453d8be1032e1d545f5893309aa2ab461e8b9d178a3722602c991079a2b246fc8c0519aa241447b4cd597a6372252ecbe914b92a965b28699115e2f5247bcb6512d22a9c47b8aa51afe150c66a8cce954b2d9447b8969154e2a946888d1719a2139466ac19714f535c66b88cd492272aa46ac4a859c1e048c51b8ddd1b620cfc5f08beb09aa30f45428bff1b692a165d286d9157a2a140918a3713ba34e44898123146e27745ad891b1a26336469c84411a62285c5a5896b15a6337a489cc23024628dc4ee8d1319b22af449f8ba500de1b644b283dd1ab226445fe4b5b96b6048c5af8ddd11a22af449f8ba50db21e84489891f1ab12d6e7078b5b024628dc6ee8db1067e2f845f584d5187a2f146df890117d12a0e51b89ed134d2d7e7078a371bba36c419f8be11b1631024f8c90f11a127764ac89551bb32c4c6ec89a69a7334e460e496f942e28646118c1c9a7327cc4d34e3b92fa38ec51b8db092a725344a9842a935f2da447ec97d130237f24a0cc4111a2250413f8ac514e20a2c6574d8789be) (q (ReplayFast.packedGroup 6 0x283e5088b6512d227cc19f8be117662dfc4e38cb317d6135461e8bc514322874602873915fa16045ff8943141e2e2c60d8c2b02a622bc6c189ef1b4a2ee42398b0b1b39283e4a1896914322874602873909f6306c6154a1193e60cfc5f08bb317d6135461e8a1d143228445078bff16162e5c4f9833f17c22fac26a8b1915b62c5c5cc847d17de276c57a8a15141e08645a38e27135227242f58b6b15e226cc65f4bef93e60cfc5f08beb09aa30f45e28e1718a92c5e56d89f3067e2f846a78a111432287449b8b17180a048c55e8ba117de38542c08a0f15ea2ce4645800517b2341c2fb89f3067e2f845f584d5187a2f1442f8275058e048464a8e17136a36bc64e8b1516592e5e5ce8b9716722fbc70a8afd0b02322c2fb8005177e2d545ec8bc913ae286450e8c0510be372a4ebcd4f13ae086464e89ab132e32f25e4c9f3067e2f845f584d51791306e1ee89ee98ab31545e84adb926e27cc19f8be114322874602885f02462b6c57a8b1913e60cfc5f08beb09aa30f45e28a19143a34e45088a0f0b02306c57a8a15142217dc002846316aa341c5ec8c3f1b5a32444da8ce71aae2b8c4eb821913552b8e4f9833f17c22fac26a8c3d178a385c6d74d5793e60cfc5f08beb09aa30f45e28e17163624dc50c8a1d180a217c6a78abd1aae158458a8ae3193a2f4260dcc1b19162ce46e78d4f0b562e2c62c895313012b6e70a8ac513de09fc5d08adb163227cc19f8be117d6135461e8bc51a9232c450c8a1d180a048c4a98e171282260256dc08b13be353a509cacf04fe27cc19f8cb3143228746028a0f1426314c69d8da11772343458f8adb0f2a31ea4a9c9f3067e2f845f584d51899373e49b8a19143a301442f8123157a35640458ba09b5b2854508859f192130364f9833f17c22fac26a8c3d1559367656d8d9d181929de5f584d5187a2f146a48cb114ee36b264ecc9d136631c264ecb5515b226ae4d489ab193935e615c8d7893b3256442f8c0317b627645a74e2f9bae363c717895496a72fac26a4a17942e28745a94c5b948a2faa707ce0f189d23f642f89471ab934e647e8d38935f26bc69c495b92b6316c6e783a912a5316e2c38c5b088232dc5d7496f92b625ba62ccd3912b63162710c95b1c41385670a8d389ca3256c7284e1392b6384a6d4c95b1b512d4e4ad8b52987730ec69c4b4b969634e266cc95b19b1255e4ad895699ef256c67b498592b62612601c95b180536164ad8d8499b7256c66d4a39947234e25edc95b17b5266603689989ad72c0450683bb1ad52bce57988cc9b8714dc6e186f9185134262888acd1a112a3639a83150126358c5468d609b1f34e46c7899f184227924aac95b1b9d34e64ad85df1a713016602895b92b625545fc833f17c22fac26a89831559256e4ad8c1d11f6266c4aa8a8305e625cc4b88ac5011a30e248fc91f1ab923ee47d88db1a7d23ee69f8aa711f633945f1895517f20cfc5f08beb09aa36d45d98b9712aa2a0c2cc897712e6238c4724ce593062f146a48cb112aa2fe419f8be11b592f8e69f88fb13062f146a48cb112aa2fe419f8be117c633945824be397c62a6c4c18bc51a7e2a5c52e895517f20cfc6da8be117d613545568aa71506217c4bf8d9b127e247c7024be397c62eac57b8c47189e2c0c6a34b0591b636b66578d8b1b59247e48f8d5895372f8c5d58af71a7e2a6c4ad8b0517f6311c5138c8b04861dd4662826f14c628946434be397c62eac57b8d3f153600145ec8e2516163202712c95517f20cfc5f08beb09aa260c55680051a7e25545fc833f1c4a2f8c2cf8b5719662ee454c8d0d0072233c54b8983178a29745888d270f3e2eac5538a830a56217c4b989751286239c5fa8b35076e019c4908ddf188a366c443897f0fc23212672cd3f154e25545fc833f17c22fac26a89831506048c59c8aad128629c2712ce251a7e2a6c5d5800517b22f8c57b8463160a339401c8c83162a2a3c2fb8a3f1bda1abc6838aa712aa2fe419f8be117d613544c18a8310be29945d98d4f0b8a2ab449f8df7191d33965b08ce51396298c20d8c88951f001462b8af712fe23325f1cbe313062f146d58d3f11f635246588a8f1b92242c657895517f20cfc5f08beb09aa260c3c68aac97f72c145d58af7191628fc6a3c6af1bd92f8e46d8d3e975734fc4aa8bf9067e2eac54b8be312aa0a4c4e2804517562cc469f88fb13062f146a48cb117f20cfc541852b12e625d46a388cf17722a645fd8dc89a8f34fc65989c71a8e236c5d64be397c62a445498881177232cc5ab4be393062f146d54a9792aa2fe419f8a97177236d46598be317652eae69f8bab11b622025d5c10f1a7e23ec4c18bc517562a445478a5d165e2d5a69fcd3f175628044aa8bf9067e2f845f584d5130621045564bab93062f146d948cd93a623326cdc95517f20cfc5f08beb145a366a500c983178a29dc6a48cb1140229744858caf12aa2fe419f8be117d6135469f8dab0f1a2ab2500c983178a34fc6d58983178a29dc6a48cb1120a32bc4aa8bf9067e2f845f584d50f1a2802472c8e517552cbe5988cb313062f146a48cb112aa2fe4541852b12e625d44858caf02de16bc4738b2f119d34fe2c08d3e97f7242c1db8caf05f62fea69fc983178a385c69f4e258b9e14046f64d3f95fa25545fc833f17c22fac26a8db5133a) (ReplayFast.packedGroup 6 0x13ec4b48c2a922324446c48a7117a534e621783611a71370e49e8c2a943315242758d389a2b1b444d14c378afa24aa487c2ff1b4128de51b8bf892972b24516894a9b8f2f4c5b28bf912da250c5558b0b1b8e2b645388aa91ae622bc6154dc7978a30f426a8beb16ca2fe46298a45181e34ec6c7898b0966091c63b87a3128628e46eb4ad9910201345338ad89ad72b7c6b5849313e533be6778dc717a133be6a48cef1c8220444874dc792721b1c6e38359186e2acc6ae48df9656372c53c4a9d92ca2d9449e8a9d1b4e1dec46f8bfd04f2334a525ca9f126e09fc5628a7111d635cc5258d14955b2b3c3bd8c8c94af2ab452b49d9943227625afcb5f1b8523f647e89ec9bbb377448f49df9bba277a4ccc99913d92d265568b489b9737746e54a4b949627b2489cddd122534f669e89ec92f337744bc4dc596be3712667cddd199d2a965af8aa4946f28dc4a048cb919627b2475c8eb13d9388e71189ec9b4336844f64d3b9a7627b2629cc5313d9369e6d389ec9bf728dc6fd49c39bba270a635cc6b13d9324e5568c929ca328647284e139432384a6d4ca191b51395672a89ec982327c46084df99bba37e25efcbdf13d939066ee8e409ae735cc4f6492b925627b2659cbb9196529266ee8a48999328646644cc39432330a5becb7d13d931166228cb2980728646014d9792b2365a5cdcd311735335e66b89ec99bb33744f64cd399a627b25edca1917b52e8651b8ba094e328dc5384a419bba29025bdcddd16f535766ee8d5c9ab737746ad4c8d9a6232326accddd1ab130e66988c38977b27c45de4bcf96be2f3a5f6cb5f17d9310e4f88c4294f72ab453d4c2b955a30aa628cb5f18a12f565af8bd497272ab45c94bfd955a2ff2636c96317f13886710896517f138867108c6d17f138864f68a191bba2d946e58db5127a2f4c4998bff1b12135453c8db116d225545f58e211bba16ec5b2893d166627fc6e4891f1c0223cc5608b151b56363c149825d01ce383c59d860d14561c043c38a329c4334f466e8e211b1e2aa44898a4504ba039c6ae81570c0e11cc58a8e0f955a29ec5fe8b291672383c63f49ff9bba27b45b2891d1236356c6ae80ed18d52b7e56f8bf8947b2ab449e833d17f931c637d85f718e228f44ff48e991d234b46b148e991d221ac47c4c6d946e2ab44a183dd157a2e845b2820b17f92aae1ee8bf89a1328644f68b4113b2342450b4b0d88e62c324b1c9ed12ca2d9449e8a9d07ba23746b988d915522aac4b14cb3996631b26dec9ed1592251c6de4e1994323864589496393da28dc4b1895f1be531b663689c71c722dfc5d94c73816e137c6394e3194322f6c589495b93da25b44d7825d1bae13ec4ad8ad31c6130be6178a44982f27b45708da7145127763bd8bf896d32da45fc4e199806285c5a7494b9296386251ccb6512da2ab45b284fb185530fe3578c3e97632c040f78c46926736d461e8bfe9aff36246c689110f1a2f4a698c2f313d92ab639c89ec96bf1ff44f649f1847627b24acc3a913d9377642f89ec946f048c4f64ab19b0a2ac24f6c9ed146e25a46ee833f17c22fac26a8c3d178a35246588b1312b227c45af8aad124e250c6988d7f155a24cc2208bb11472377419f8be117d6135461e8bc51a9232c44f88b5f13ba305c2208bb1147227745568ddd067e2f845f584d5187a2f144f88acd15962d2c50683bb1bd2184c5ad884114b2360c1498c7f05422602566c9ed155a34c44a18969159a13946158bfd165222bc3b4839513da11045d88a3913ba28dc5568d3112d2256454189a71aca35d44c48ab5161628341dd83f91bd22c3a60bccaf182e1e345ad8dab1a6626026bfcd3709f630ac2a1881300de13946bf8ba51a2e2a8c5388caf18be376268bc9ed12d2377419f8be117d6135461e8bc51a9232c44f88b5f124e250c6988acd1a2e32bc4788db514e22a146888bb315862ae460b8c4d19a124ce6988943124e27b44b48ddd067e2f845f584d5187a2f146a48cb112b227c45af8ac9150a2af465788f5159a24cc1ca84e51ab230ac5fe89f78ed226446b24aad9bba0cfc5f08beb09aa30f45564bb19bba0cfc5f08beb09aa30f45d889431559361e2088d8697632ec44f689691bba0cfc5f08beb09aa30f45e28d49196227c45af89f71a26236c551896f10262a0c6be8caf1b6a29c45ff496f93ee236c5518aab12de2ec44f6896918562ff4457898d150623dc61c49f7976227b44b484e5185622bc4fb8a8291b7377419f8be117d6135461e8bc51a9232c44f88b5f1a262b346578db511b62b145ff48db9bba0cfc5f08beb09aa30f46da8bb114e22ffa566c9ed11ea2a744b4895916be360468b496f888225bc5a58acd1bba0cfc5f08beb09aa30f45564acd959a2b2c5d889ed12d2377419f8be117d6135461e8bc51a9232c44ac89f116be249c4a18ac511b6250c4938acb13da25a44ac8b5f0f42370408e48db94e22e8465788f511b635c46978ab1187209446c24dc19b8233ca6c3c9b11b0d33fe5858cff18a927ce4d78bf8943328644f9833f17c22fac26a8c3d178a30346d988410f1a29da67cccf918ed29de4f9833f17c229da50cca191b69346657c8d1894af25244b48a56943327cc19f8be117d6135461e8bff143228745078e1514222d945d98b7f138e30140918943158a02345388a1313dd)))) (q (q (ReplayFast.packedGroup 6 0x262c57d8a191552375c00485f717ce2c1c58a8a391afe279470c8bed067a03345fe8bf3155625846598bd317792ee65dc84fb13ca35fc47a82ff1b2d2c963bc8b24986f311c5fc8b65096630dc5e28bd3187a2aac26a8c5318b530de5548dd716ca30dc2c08b3114c237344cc89e516be2972623c98b15f628645548dd7188e17dc2318c0f17f22c2c6e38dcd1af2262c50c8afb188e118c2fb8b0b1b8e37346d88c0317f2001462b8b5513b62aa46eb89d31ba2354c4f98b4f078e25945068b01192626b459485c31392290c4c04d7996ca30dc4aa8a0d160237a46bc84e318ed371e4c58a1915f6311c2fb800518ae2f145e98dc715e627c453c4aa99b6a2b245548bff1656274c6da8ac915522ffc5958afb14320fe44c58c47000a315c7048adf17a636544c08db30d8e17fc5334aa996161e8c4c58aa907f22cdc5a08adf17f224b446e8aab12c636846298ab515a62c3c6c880a9181e349c6274d9198ee169c12382b9148a36447174aa997f224b458583f913161e8c5548d0d15b20014627cd6b189d2aa64c58943155625945388aa9156635cc6238b1f19f1350e6a18b8311a127fe0458b6495932b245b289ff15562f4c59c8dd7199e373452e893913c92ce66da892d13fe2aac5ff8c3d09aa0fe45fc896515be2fac5e98b3915922d9458e8dd511be2bdc35785c5170e17dc0028177181e2f646818a2b0c1a29ec0418d83110209f46394d83930227546c18d0114c131ce63989a3027233ba680cd0115ae39026c1cd83056a32724ffcac913fe2f4c62e8d8913c931765648b6518ba0cf45fc8e1912ca261c51e8e211bad31766da8b1d1baa2ff44b28bf893ff36d45b28b1d1baa2af45d08c6d1492082c48889ff18b92b264c58db512d22c746ea8ac9181623ac5fc8db515562f4c58e8dd51b9236d46058aab1ab636c44fa8a4109aa2f4c5f883f913ca2ffc5f5896916f62c746ea8ab3156e2afc6238a791b56118c0bb85c50d5e2d846818b0d145629143b48e2314f6012c70c4dc99bba37246058aab1ab625844af8b23148213545e98bf10f462cdc5f58b4112f22c5448b83591022246c4c08dab18222bf415a8c2e92f336d44f28b1d1baa25e447e8b951c3123ae5fe8c2b0eaa22bc3b48bf9153e232c6d088eb1af62aa40558d59132235925f8cdb513ca2c746ea8dd717f230dc70c897917e207a46e44d5b95562f4c6c44a419b6a302c58e8dd51882240c61e8bc517fe35244938aab157a32c45388caf11ea36f46bd80ab13ef25a45fe8c2b13ee35624e8c9d115bd27666c789dd13b124e649c8a4103d22aa46ad8bdf1a612d7e70c80d316bd2ee65dc8e1912822fe261bcad3186d26b64d689b719d12d7657d8dd109262d7251ec93d147a2ff46e18e1902ae244c49585051ab5340e22c87791a05311e56f8c4f188e124c58089f294cf2204686804d14ce001468f897b1762332251ccadf17f21abc51c8a9916a528e66da8c3d17fe250c5558b9d14712b5e4088a5c977b2b5c5de48cd95f61abc4668b5d96ba2c1a5a9ca4516a52dee5fc8db5143224b46eb8dd516f62b02496c95103de09744f94a1992a2384c50c8db096f736d44a8896116f624b44ad84eb1ba92dee1ee895116f639546d88e13149e24ca5bdc3dd128213ec4b48a7b1caa279470c833d132225e45bd81e917a6372272acbd31b112dfe5bf8bb29983240c5f584d49207242461e8bc4921324244818dc89883241461e8bc49b17362c620495192a233045d989511b1e27746d889e51caa25445f584d51b1e27744b48c17115e30ac4a189329cab2d944ec8d4f1b52375c5728e5492a3363c4ee895118d625444f28db11b1e292c6d48dd71caa25945fc4a4b9b1e25446d889dd13b22cac5728db5178a352465889e513ba2d245fc8e19159e2b2c5258bfe98d72d944b48c6b16ca25a44f28db117c2277460b8da915c21a644578dd7145234f45c98c2b159e38644c78943131a2f3c5ea8c3900ee172c58a8abb17e6285c53c836f17a617145c2803914c1285e5ff8db498d731ac6ea8db498d730ac4578da717f1395649e89dd164630ac5a48bf90b86386469e8e550d92024c6358aac95cb25945fc49d993b22b944b38a1692a3363c4a88dd7154634e46c48bc516562774572896517f133b64578da717f12a8e69c8aa3128e2cac5e28dcc954727745b28969185622bc6d38bf892a3363c4ee89511b1e24f455189dd17f225945fe820b19da2f4c6e6495196ca2b044a18bd31b992b064b484fb18552a8e5f08aa30b962fcc5fc8abb158e2b044ee8951120e2c8c6d3896515be253c49e88e918d5253e4a78aa5162a36246c68ddb178a171401c836f170a2caa551cac715822a8c4ee8951129a2434483894f164637145f684fb0b8632640838d3517f2369c54e8d6291d3170c6154c6b92ca369c551893d18562ff427d8279153a23a46354951929a2544568875918862a9c6464ced84fe2e8271dce3b13322972530cd4914c233b44808be8920b24144858dc895cb24f45608d5902ae2ff24e8c5c513a22bdc2dd8ae5187d2ef65de8a931b5527fe4b38bfc9a63039470c4a999532063456b8bbc99ab3094482890319a92ece5d98db49c77034c71d49599c6230ec2178d36977325a427d8c9293e32aac6fd494192da2b4c2be8cdc9c7738ec03b8b5f1c31247e567890e93db) (q (ReplayFast.packedGroup 5 0x2f845f584d5187a2ffa474c94911d138c671889591a6e261c1b08e1496272c4c69b4a6197c22fac26a8a61187a2f126c7c3dd17b6384c6ec4cbb997627746c74cbb93a632ec5aa8d8693bb2f845f584d5179a31525edcbdb1bb136a66ec8da91389363e5f08db517d6135461e8bfe99832f846604d8b9b162f865f08ac9867e2b246c789dd127a25a46e68bd3158a250c488891f17f125a64b48ced17a6309449e8ac91b1e27744f28a571212260420889b1120a25445ba8a611c762e6c6eb8a45159224f46c789dd123e2fe2522ccaf148a059c20889b115922544123833708e6368c63f840d0c26315c5c68d51141a2da2522ca4517d613543c6893292d336d45648d8f127a27744b48dd5185622bc6d38bf899db24f44b48ac91b1e27744a18ced185524f65648d8f13ba2d9449e8acb1b9a2f4c5628c6d12212b2e6da8acb121224144f28b65159236c44ec8c03153a24f46c789dd12a230946578c3717fe2b7c5958a29159e2d944f28e171592363c4ee85c317f225946e14e179bae1e8c6128acb1b62300c54e893d1592363c4ee89d31c2e28dc4ce8adf09aa28a45f58a9f1b4e25945a48bfd185638645a782790c1a34f421b8e0d14562ccc4778787151a2ab457c8c26955b2ab45638a60959f2a7c5678da712ca26045a48bfd185626c42088b751c322d3c13c8a611a7a3834563891d151a323261bcac502c62e82565cb65127a2b246c789dd17a62b7c5628ba11452082c4b28bfc953b2d945648d8f13ba279456f8a2912ca2d2470c8acb15392b265d98db5159230dc5958bc51a9232c44c58a4f120631045ff8d4f1552375c56f8bf914322d9449b8aab12ca258c5ce8c2b195e2c2c35785c50aba1e345158dab0ef2340c2c08d1494332b2461b8b2b1552375c6da8bff12862aac5604c3797f230dc50c8afb16de17ac4e98d530d3a0f1c58d8b51162a37442318645188e16bc25985811662262c5548dd7135e25944c38b01160e2cfc503894d13ca386419e8c93094a2df2503cadf1552375c5038a391afe279470c8bed18a22cd4066868d16522fcc6528c4496df36d461b8c47096616044c58a191552375c5fc8b6f156a2c044d78bb91ba222cc5d18bbf13a225546bf8dcd12c62f4a4aac95512561b245228beb09aa26745558b9c96df262c5fc8adf16de338c61b8c47096616045988afb1432276c5548dd713a6302c5ae88cd13e6261c5068de916662b746bb89c9127a25945f38d250d46037c5924d259a4a28e46bf89e51c320cf45fe8aab12c22f4c4ce8bbd16a534964e98afb160e001462b8d530d3a0c3c6924be797f2259461b893d188e16bc25985811662) (ReplayFast.packedGroup 4 0x243a6a4cbeb09aa30f45e28d4917fe350c5304d5d984a2fac5ff894916fe28b449f8abd1aba258c65783dd14e135766128bff17d625245bf8a2d127e2af4493894b1aba236449f892716ca2af45248cda9abb35745698abd19ee251c48c8d6e9abb2d945248cdb99b635644b38d5c95a706dc1458cae95932b245698c011875336e4ab897d19b5241e483891b19b62b4c66e4dbd927e2af44938dbd1af636040558cd907ba27da6aec0ed19a5251e4a38d5c97a32fac26a8bcd17a1282e5058b0315fa16042e78d4a929330945f584d5129232ec61e8bc51362363c718894313da2d946fd8bb3173229845ed896511d227f44c049b197d6135461e8bc5129226c45e68b4518a926c66a48d4314c12d164d88b44921f243c6574d4b8a62352a65dc949184a2fac26a8cbb187a363c2d58e1312862f146ec8965162623a4560898116ca37ec5d98c4d14c132ee4a48cbb1b162fac26a89d31be22bec5308d4399aa350a57dcafb1a32086415a8581001222cc5408c9c97671e344208cae9b172fac26a8bcd18a935c66c58d7097c32f846a78bb29387270c6da4c4d989a2eca494cd8b125136066c58d809af7362c6bd4ac9959232ca5f5cbe117d532be6c58cc1195d332e6c58cc119952e665cc8bb297ff2f846da8beb09aa30f45ff49499b6a))) (q (ReplayFast.packedGroup 3 0x2af449f8d591bba249c52e8dcd1232245c48d896d157a24fc6ac89271b96292466988cb10c62e844af8cd71b0a33046704d859b0a2612669c92713fe03b46698ba092db2d944b688cb1ae224a46958907156212344af8a711aaa2e82558c907122e12345584cd392ba334a5edcbdb17d613545f08d4317fe2af449f8c3d178a37744e18a5d03d227147288dd897c325245f04d439a862bf46a48d5d184a2fac4a48b7f145a2ffc1ee8c531592243a6a1cbdb15fb352457e8d4313aa2fac26a8bff12922dfc5168b0b0b02282c5e68df9162a33fc5aa8b6718e2330a6a1cc2517fe2f4414581b7195d243e49f8abd14e2) (q (ReplayFast.packedGroup 2 0x28b46128b65195e25245ff8ac51766250c5384b6596ca25245ff8d3b1766250c4f68841138a29846d48d3296cb2d945d9cbff011a25225b2cb6517fe30945f584d5176637ec6268a6097a32f445ff8c25036e0a2c657497d929225f44ab8dd91a12332a4a4cbeb09aa25244a58bff17c2270c61e8bc517b6) (ReplayFast.packedGroup 1 0x17fe2fac49f8949158a30944ef8caf176629c24efcbff17d624fc4a48ac51766277c6ee8ba111b227fc69d897d1b792fae5f58bd116fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000002200040081045000000100020440000000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000002200040081045000000100020440000000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b64 : plus l z d 64 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ _s 63 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b79 : plus l z d 79 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ _s 14 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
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
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  exact peel_all [9,34,58,66,102,106,113,128,156,158,162,168,175,186,201,205,234] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b51,b53,b56,b64,b78,b79,b81,b84,b87,b93,b100,b102,b117]) rfl
