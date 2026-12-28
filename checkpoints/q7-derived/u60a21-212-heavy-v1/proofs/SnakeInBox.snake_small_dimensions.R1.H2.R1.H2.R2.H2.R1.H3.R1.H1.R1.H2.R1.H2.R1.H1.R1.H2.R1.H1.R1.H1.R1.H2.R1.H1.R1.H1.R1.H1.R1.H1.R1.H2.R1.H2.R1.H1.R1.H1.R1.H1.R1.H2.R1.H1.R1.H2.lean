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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 931005867666333557035696324664)) (leaf 54494462076)) (.fork (.fork (leaf 42682916941) (leaf 4456849)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 4571575)) (leaf 4571547)) (.fork (leaf 120406926319643) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 57990033)) (leaf 439079592649)) (.fork (leaf 68725718556701) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4587983) (leaf 120406926254107)) (leaf 4301323)) (.fork (leaf 138003407855771) (leaf 134702322327605))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 1049828770395719859609753681960)) (leaf 4342025)) (.fork (leaf 53205321) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 5021876)) (leaf 140204444672231)) (.fork (leaf 53959077) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4292989)) (leaf 469282267927)) (.fork (leaf 141304358969569) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 1188490447982663666200514658400)) (leaf 1242968575382764907674482425974)) (.fork (leaf 792339658304644129070137081888) (leaf 13745036271621))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 653673446877058986332691415044)) (leaf 1015176725534081272640691126410)) (.fork (leaf 4489697) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 990414902064898750246649167888)) (leaf 599)) (.fork (leaf 68727597867061) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 97318390276241)) (leaf 58384685)) (.fork (leaf 44) (leaf 4407751))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4292877)) (leaf 435857973953)) (.fork (leaf 52883652708) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 112705378295821)) (leaf 443509318355)) (.fork (leaf 100617059377319) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 4268551)) (leaf 470758843163)) (.fork (leaf 4424105) (leaf 133606166782051)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 16084304263614980227)) (leaf 105015105904687)) (.fork (leaf 96214716899371) (leaf 97318524526737))) (.fork (.fork (.fork (leaf 57056031) (leaf 30239724199943)) (leaf 68725718491165)) (.fork (leaf 114912724033613) (leaf 95118829920301))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 132506789388489)) (leaf 138005018599603)) (.fork (leaf 817101480593356629586108497930) (leaf 53002939))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 141303956119769)) (leaf 250)) (.fork (leaf 1158785629363652716749034520660) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 66528037642341)) (leaf 4325661)) (.fork (leaf 48051224604) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 737863646672391243276268879882)) (leaf 4522389)) (.fork (leaf 665) (leaf 467671458581))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 85222151577731)) (leaf 57088803)) (.fork (leaf 4210971) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 68726792429613)) (leaf 455590388467)) (.fork (leaf 83022322917507) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 53328528744465)) (leaf 1188499817268446144018875940960)) (.fork (leaf 45636067449) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 85218258296859)) (leaf 136904835915977)) (.fork (leaf 4424165) (leaf 4211043))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 466060649233)) (leaf 1247920940039705215139034103928)) (.fork (leaf 4243837) (leaf 4522493))) (.fork (.fork (.fork (leaf 4325665) (leaf 138005018534011)) (leaf 56138415)) (.fork (leaf 11545476112387) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 14844950634499)) (leaf 454248047345)) (.fork (leaf 14844279480323) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 48453926946) (leaf 141303419248833)) (leaf 35737416605713)) (.fork (leaf 106114751783085) (leaf 118210990497927))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 44531361898505)) (leaf 69827243532351)) (.fork (leaf 4276537) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 61029271330831)) (leaf 139104127393965)) (.fork (leaf 4555201) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 4366867)) (leaf 53942691)) (.fork (leaf 57613155) (leaf 139104127590573))) (.fork (.fork (.fork (leaf 4424097) (leaf 4292895)) (leaf 48185458718)) (.fork (leaf 54303183) (leaf 92919001391241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 48934106603545)) (leaf 645)) (.fork (.fork (leaf 123709622493337) (leaf 4555257)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 139104664461493)) (leaf 55056939)) (.fork (leaf 123709085556881) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 1257824460501553204927940493436)) (leaf 53332555767885)) (.fork (leaf 4440475) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 47380054034)) (leaf 4407803)) (.fork (leaf 85214231748619) (leaf 432904823479))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 124807791796355)) (leaf 965653078595662189055595044870)) (.fork (leaf 1064685864255900868649226977326) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 112707257475149)) (leaf 4440493)) (.fork (leaf 99517816021045) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 625)) (leaf 4342043)) (.fork (leaf 68727060930605) (leaf 4243813))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 127005338427527)) (leaf 4391255)) (.fork (leaf 72019286728707) (leaf 4342045))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 762606125262424593148619816980)) (leaf 54876693)) (.fork (leaf 58384665) (leaf 681))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1247920940039705221737177874552)) (leaf 112707257376845)) (.fork (leaf 4538777) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 107212249784323)) (leaf 4358525)) (.fork (leaf 4522451) (leaf 55990941))) (.fork (.fork (.fork (leaf 4440523) (leaf 112713163448397)) (leaf 39033669476355)) (.fork (leaf 123710025162959) (leaf 846815668756404478836625522758))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 1163730740281207899548793618518)) (leaf 58006419)) (.fork (leaf 4391239) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 66524279119897)) (leaf 1267728283084220674327277207680)) (.fork (leaf 841863304062539150880236142612) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 53331750395921)) (leaf 101717107974313)) (.fork (leaf 1005271995260933923337441165334) (leaf 51129237069837))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4243805)) (leaf 52228882915351)) (.fork (leaf 141304358772929) (leaf 135805324288227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(endC h 11 true (by decide)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 43891023967)) (leaf 99509627953173)) (.fork (leaf 1104319288916514748262704726078) (leaf 8246941245443))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 112706183602251)) (leaf 4555235)) (.fork (leaf 631) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 66524279136309)) (leaf 46843117578)) (.fork (leaf 137997233119323) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 43756789853) (leaf 141304224768237)) (leaf 41877512257)) (.fork (leaf 473846227747) (leaf 4292961))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 109411541508227)) (leaf 4260193)) (.fork (leaf 124802288099427) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 55450203) (leaf 4366867)) (leaf 5218380)) (.fork (leaf 123709085196433) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 141304224686305)) (leaf 4407799)) (.fork (leaf 136905775308983) (leaf 1138976170883411369896294056012))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 871577492225609516479219892256)) (leaf 85221614641283)) (.fork (leaf 615) (leaf 137997233135739))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 990405230067978467210733617168)) (leaf 140204578857083)) (.fork (leaf 4571573) (leaf 55777923))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4243781)) (leaf 671)) (.fork (leaf 16079734143533146123) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 58384671)) (leaf 436126442177)) (.fork (leaf 53330676293663) (leaf 57826173))) (.fork (.fork (.fork (leaf 58384741) (leaf 1129071441495734758279226654792)) (leaf 5218911)) (.fork (leaf 69826572574767) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 1143928535577249675704961974350)) (leaf 1084509830362490931464203714614)) (.fork (leaf 827006209980988204657079271438) (leaf 4243789))) (.fork (.fork (.fork (leaf 4456857) (leaf 4588033)) (leaf 46440415236)) (.fork (leaf 101716973494325) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 891386950410702958152473182248)) (leaf 99513654485013)) (.fork (leaf 136904298930329) (leaf 4456929))) (.fork (.fork (.fork (leaf 53017886822) (leaf 4489665)) (leaf 4276563)) (.fork (leaf 58186665) (leaf 141303956250849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(endC h 14 true (by decide))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 478275953455)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 140204577906811)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 4227425) (leaf 85221748859011)) (leaf 30238650343447)) (.fork (leaf 29138736029701) (leaf 4227453)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4489645)) (leaf 4530727)) (.fork (leaf 4530727) (leaf 56498907))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 29139004465157)) (leaf 58384669)) (.fork (leaf 105015105871919) (leaf 4972590))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 26)) (leaf 40669405231)) (.fork (leaf 4358513) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 4563499) (leaf 35736342732825)) (leaf 473980461859)) (.fork (leaf 1030033819615609698666218127392) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 454113813233)) (leaf 141304224555201)) (.fork (leaf 4407767) (leaf 466194883345))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 123709085573321)) (leaf 476799378221)) (.fork (leaf 54532587) (leaf 123709622395033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 861672761804897222335639683100)) (leaf 46732801122309)) (.fork (leaf 4276601) (leaf 460288582399))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4358443)) (leaf 18144022437905)) (.fork (leaf 4227417) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 4276551) (leaf 1267728283084220674327277469824)) (leaf 4522491)) (.fork (leaf 140204578660475) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 38790127635) (leaf 110512261243017)) (leaf 4391281)) (.fork (leaf 635) (leaf 4571553))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 131403384938543)) (leaf 136905775440087)) (.fork (leaf 4334095) (leaf 58384695))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 119311441272983)) (leaf 106114751766697)) (.fork (leaf 130) (leaf 4243755)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 673482905652448238364382052364)) (leaf 85214231765019)) (.fork (leaf 127007083520135) (leaf 4276531))) (.fork (.fork (.fork (leaf 18143082831881) (leaf 473711993635)) (leaf 99513654550581)) (.fork (leaf 39033266823171) (leaf 1158785629216065251710269030484))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4260111)) (leaf 68725718556749)) (.fork (leaf 56548065) (leaf 4227441))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 34636696870927)) (leaf 4325755)) (.fork (leaf 128108608643271) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 127008828350631)) (leaf 4407743)) (.fork (leaf 990414902064898750246514917392) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 4571543) (leaf 58384705)) (leaf 24740957888517)) (.fork (leaf 4391247) (leaf 62129722662957))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 53332690001999)) (leaf 128106595147973)) (.fork (leaf 461496689413) (leaf 4391243))) (.fork (.fork (.fork (leaf 51809779796) (leaf 26940249612297)) (leaf 1084509830362490931463398277174)) (.fork (leaf 30238247673863) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 67627817787491)) (leaf 931005867666333555936184696888)) (.fork (leaf 443643552467) (leaf 4456873))) (.fork (.fork (.fork (leaf 4538769) (leaf 136904835899561)) (leaf 55827081)) (.fork (leaf 24740152582149) (leaf 127008962797667))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 881482221023039860632889884708)) (leaf 58384717)) (.fork (leaf 51407077454) (leaf 4506087))) (.fork (.fork (.fork (leaf 470893077275) (leaf 68727732084829)) (leaf 136901614280857)) (.fork (leaf 122609976533143) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 4538849)) (leaf 629)) (.fork (leaf 53332689936415) (leaf 4260175))) (.fork (.fork (.fork (leaf 4374827) (leaf 119311441666201)) (leaf 123709622067353)) (.fork (leaf 80823433846787) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 35738356146207)) (leaf 4407783)) (.fork (leaf 55528894341157) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 4325659) (leaf 57629541)) (leaf 14844816416771)) (.fork (leaf 4473315) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 53332287348821)) (leaf 653673446877058986333161201670)) (.fork (leaf 53332555767837) (leaf 4342033))) (.fork (.fork (.fork (leaf 4440533) (leaf 56924943)) (leaf 55024167)) (.fork (leaf 135805189939383) (leaf 67627683438643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 119311441666247)) (leaf 4506061)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 58384767)) (leaf 5021748))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 577)) (leaf 4456953)) (.fork (leaf 58384693) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 69827243663455)) (leaf 136904298930377)) (.fork (leaf 99515801968661) (leaf 131405532487823))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 125909316690019)) (leaf 4268551)) (.fork (leaf 101716973658265) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 802244385921482852506127581188)) (leaf 35736342749201)) (.fork (leaf 141304224751841) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4489723) (leaf 1064700371882249584611597336622)) (leaf 118211393167559)) (.fork (leaf 583) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 92919001325703)) (leaf 461765157637)) (.fork (leaf 44531361882121) (leaf 4424081))) (.fork (.fork (.fork (leaf 4391269) (leaf 105015105872015)) (leaf 61027123585039)) (.fork (leaf 940910596906454227163330347068) (leaf 56695539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 51132727140421)) (leaf 137997233119347)) (.fork (leaf 1252872095844639916863203786938) (leaf 475322802985))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 58384737)) (leaf 85218258313243)) (.fork (leaf 100617059360903) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 123709622460617)) (leaf 51944013910)) (.fork (leaf 117111747322053) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 4538779) (leaf 4571567)) (leaf 851768033450220264447797690392)) (.fork (leaf 713101822022495500225963294736) (leaf 96210421899279))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 88520954912905)) (leaf 4440573)) (.fork (leaf 4522423) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 4407727) (leaf 4440525)) (leaf 4227357)) (.fork (leaf 95111849844781) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 127005338443943)) (leaf 653)) (.fork (leaf 128106594902153) (leaf 62129856700463))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 4227381)) (leaf 1109271653573446052925511303232)) (.fork (leaf 139100905971885) (leaf 42280214599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 1238016210762704572061983604852)) (leaf 52229017165851)) (.fork (leaf 7194383321030331514884) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 56875785)) (leaf 452368769771)) (.fork (leaf 110511187435657) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 438945358537)) (leaf 4588001)) (.fork (leaf 1049843277800734667185862017064) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 135805726941411)) (leaf 1178595087991454503742496538716)) (.fork (leaf 4424149) (leaf 34638307647519))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 35736342749209)) (leaf 69823350956063)) (.fork (leaf 113811198697607) (leaf 47245819920))) (.fork (.fork (.fork (leaf 42145980485) (leaf 53331750412305)) (leaf 53582199)) (.fork (leaf 935920755438411884356153589818) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4292891)) (leaf 58383297)) (.fork (leaf 4235779) (leaf 470624609051))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 33538661785629)) (leaf 136905641074869)) (.fork (leaf 434515632827) (leaf 58384687))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(endC h 22 true (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 51133264076869)) (leaf 124808194449539)) (.fork (leaf 767577834835412069279418597398) (leaf 53746059))) (.fork (.fork (.fork (leaf 4292893) (leaf 4440501)) (leaf 1143928535577245169356555534414)) (.fork (leaf 655) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4440571)) (leaf 67627683438675)) (.fork (leaf 57105189) (leaf 4227421))) (.fork (.fork (.fork (leaf 4571561) (leaf 4260113)) (leaf 4506063)) (.fork (leaf 4309265) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 140204444672215)) (leaf 35737953542169)) (.fork (leaf 106113677861009) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 4465183)) (leaf 4522465)) (.fork (leaf 593) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 136904835915945)) (leaf 52231030431771)) (.fork (leaf 4456905) (leaf 136905775554793))) (.fork (.fork (.fork (leaf 55614063) (leaf 55531042086981)) (leaf 58384727)) (.fork (leaf 4276567) (leaf 4374811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 127004935774343)) (leaf 4407703)) (.fork (.fork (leaf 53565813) (leaf 95115071037483)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 460020114175) (leaf 649)) (leaf 56892171)) (.fork (leaf 464449839883) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 76424849481731)) (leaf 1138976170883411369896697167948)) (.fork (leaf 575) (leaf 4571545))) (.fork (.fork (.fork (leaf 66527500640313) (leaf 464584073995)) (leaf 141303956300009)) (.fork (leaf 51132727140365) (leaf 69825498701903))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 58384753)) (leaf 53332690001951)) (.fork (leaf 53330676293661) (leaf 61028197523471))) (.fork (.fork (.fork (leaf 4227393) (leaf 53025075)) (leaf 4456865)) (.fork (leaf 4211023) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 114912724066501)) (leaf 4456879)) (.fork (leaf 35737416622125) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 54499815)) (leaf 96218610196615)) (.fork (leaf 4424161) (leaf 68725987057749))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 99517816152117)) (leaf 464718308107)) (.fork (leaf 54663675) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 55040553)) (leaf 123709890928845)) (.fork (leaf 4506031) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 67626072694811)) (leaf 130304007577645)) (.fork (leaf 4276565) (leaf 4227433))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 633)) (leaf 35736342700049)) (.fork (leaf 455456154355) (leaf 136905775440055))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 57072417)) (leaf 1143928535060736335292688089166)) (.fork (leaf 58203051) (leaf 141303956185305))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4555261)) (leaf 40133315338247)) (.fork (leaf 58384761) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 461630923525)) (leaf 96214716899343)) (.fork (leaf 693292364427837485998026178580) (leaf 4391257))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 1030033818471898054197563752480)) (leaf 38655893521)) (.fork (leaf 4309361) (leaf 4555259))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 55974555)) (leaf 57645927)) (.fork (leaf 130307497500845) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 4522401) (leaf 4563499)) (leaf 95115071070253)) (.fork (leaf 52212482138) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 53286355050)) (leaf 45631544647683)) (.fork (leaf 127008828317795) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 137997098901595)) (leaf 55433817)) (.fork (leaf 35738356211759) (leaf 131404458745903))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4276489)) (leaf 105015105675311)) (.fork (leaf 1010214688548219814063071363096) (leaf 4473289))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 1010224360840251973481320742936)) (leaf 25839664226311)) (.fork (leaf 56908557) (leaf 17044242358287)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 130306155323469)) (leaf 114912858317001)) (.fork (leaf 69823216672815) (leaf 4522489))) (.fork (.fork (.fork (leaf 4506083) (leaf 4260201)) (leaf 4522391)) (.fork (leaf 55401045) (leaf 4292929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 1109252612881106658073752371264)) (leaf 128104447402121)) (.fork (leaf 4276503) (leaf 4235779))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 97318389293101)) (leaf 26939175854089)) (.fork (leaf 96218744217647) (leaf 1124119076801887445271303995462)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 46574649350)) (leaf 663578176264681548157429039108)) (.fork (leaf 1079557465668652625655670014100) (leaf 442032743119))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 99517815234611)) (leaf 119311441764553)) (.fork (leaf 123709622493385) (leaf 1005271996146404661023355322390))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 45099130993)) (leaf 127008023060679)) (.fork (leaf 53795217) (leaf 53401953))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 138005287166179)) (leaf 463241732871)) (.fork (leaf 55530505150469) (leaf 688339999733882083300511727622)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 105015105904783)) (leaf 134705544077493)) (.fork (leaf 22541129293829) (leaf 463107498759))) (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 112705378295877)) (leaf 990414902064898750246649135120)) (.fork (leaf 4407759) (leaf 53385567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 85214097530899)) (leaf 53778831)) (.fork (.fork (leaf 107211712913411) (leaf 4473257)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 123708011454617)) (leaf 4391251)) (.fork (leaf 137997098901619) (leaf 4440469)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4522453)) (leaf 99509896388659)) (.fork (leaf 464852542219) (leaf 133))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4374849)) (leaf 4309293)) (.fork (leaf 48933703852101) (leaf 53328528793617))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 50064736314)) (leaf 52822711)) (.fork (leaf 851768033450251791294590943256) (leaf 4555265))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 12644987756547)) (leaf 4473301)) (.fork (leaf 861672762837928402911926845516) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 767577834835439091427274276902)) (leaf 4473241)) (.fork (leaf 56187573) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 4571585) (leaf 7129)) (leaf 141304358985919)) (.fork (leaf 4227373) (leaf 4424137))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 708149458509379421723259224078)) (leaf 4210987)) (.fork (leaf 130303739125805) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 42817151055) (leaf 1049843277800703140339202981928)) (leaf 96218475782191)) (.fork (leaf 1188499817268455153417153937504) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4243741)) (leaf 121510330736837)) (.fork (leaf 688339998553290462583100424198) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 66528305913909)) (leaf 1064700371882249584611865968782)) (.fork (leaf 437603017411) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 136904835670185)) (leaf 4555181)) (.fork (leaf 4473239) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 57285435) (leaf 53762445)) (leaf 136903762026697)) (.fork (leaf 140204713140347) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 1242968575382764907675556167798)) (leaf 53332287299617)) (.fork (leaf 641) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 44964896879) (leaf 585)) (leaf 4489627)) (.fork (leaf 68726792233005) (leaf 4211039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 441898509007)) (leaf 4497955)) (.fork (leaf 876496006111077417330701516834) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 4538837) (leaf 4522395)) (leaf 4571537)) (.fork (leaf 4276535) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 140202833862863)) (leaf 4260161)) (.fork (leaf 1247920940039705221736103870584) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4407775) (leaf 1158785629363652716749034913876)) (leaf 767577834835439091427274276886)) (.fork (leaf 1059748007188411278803332268172) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 52642485)) (leaf 45501833335)) (.fork (leaf 42686259806) (leaf 4276579))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 443777786579)) (leaf 31339772813337)) (.fork (leaf 55073325) (leaf 141300197744801)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 62126769446957)) (leaf 127005875314855)) (.fork (leaf 58022805) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 40132468775) (leaf 657)) (leaf 440690401997)) (.fork (leaf 767577834835439090877182820374) (leaf 141303956283609))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 451026428647)) (leaf 4440531)) (.fork (leaf 623) (leaf 43085619283))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 23641312026627)) (leaf 69823350956087)) (.fork (leaf 136901614297269) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 72019286745091)) (leaf 53330676293649)) (.fork (leaf 911196409186092210184164016208) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 122) (leaf 56515293)) (leaf 54335955)) (.fork (leaf 56531679) (leaf 42951385169))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 62127843434573)) (leaf 639)) (.fork (leaf 136905641205941) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 56367819) (leaf 99509896421429)) (leaf 792339655980340863884071403552)) (.fork (leaf 4325725) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 15971647750865510403)) (leaf 4596271)) (.fork (leaf 4432411) (leaf 4260217))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 4276581)) (leaf 1247920940039705221737177612408)) (.fork (leaf 4301323) (leaf 136904298930391))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(monoC true 9 5 (by decide))⟩,⟨(monoC true 21 7 (by decide)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 7147429601283)) (leaf 4456887)) (.fork (.fork (leaf 67626206978075) (leaf 841863304062557166928214392852)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 673) (leaf 827006209981051255601953849414)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4325697) (leaf 4260119)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 846815668756377456688769843222)) (leaf 106114751766673)) (.fork (leaf 34636696870935) (leaf 4227345))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4309347)) (leaf 72018749874179)) (.fork (leaf 4432411) (leaf 4407687))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 139105067032699)) (leaf 139103322218701)) (.fork (leaf 469013799703) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 54696447) (leaf 4260209)) (leaf 74225826193411)) (.fork (leaf 473577759523) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 42334217674757)) (leaf 123709622509769)) (.fork (leaf 128107132035271) (leaf 4456897))) (.fork (.fork (.fork (leaf 4292987) (leaf 931005867666333557036501762104)) (leaf 96218744414255)) (.fork (leaf 114912858284177) (leaf 4407683))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 39058595863)) (leaf 4391267)) (.fork (leaf 136905775554777) (leaf 4342113))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 137996964618331)) (leaf 911196409186092209084383756336)) (.fork (leaf 76425118900227) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 119311307448473)) (leaf 1158785629363639204299945443412)) (.fork (leaf 95115071037453) (leaf 88520954929289))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 437468783299)) (leaf 57269049)) (.fork (leaf 35737953558581) (leaf 475188568873))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 66526963769429)) (leaf 4538785)) (.fork (leaf 4276505) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 643)) (leaf 67626341195803)) (.fork (leaf 4555177) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 4260159)) (leaf 55958169)) (.fork (leaf 53823291506) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 103916265447477)) (leaf 4538755)) (.fork (leaf 1064700371365736244199323451438) (leaf 4391293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 101717107974297)) (leaf 569)) (.fork (leaf 4374801) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4424189) (leaf 4407755)) (leaf 4596271)) (.fork (leaf 95117218521101) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 55630449)) (leaf 133605897429091)) (.fork (leaf 4292907) (leaf 4522487))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 130304812884013)) (leaf 866625127531766708720460480542)) (.fork (leaf 141302345244833) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 40266702889)) (leaf 56171187)) (.fork (leaf 106115691372719) (leaf 56711925))) (.fork (.fork (.fork (leaf 4588005) (leaf 106115557138605)) (leaf 53332690051153)) (.fork (leaf 4424129) (leaf 112705109844037)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 469148033815)) (leaf 62128917192777)) (.fork (leaf 1143928535577249675705230868558) (leaf 58384765))) (.fork (.fork (.fork (leaf 4227337) (leaf 106115288703129)) (leaf 43488321625)) (.fork (leaf 4522421) (leaf 54712833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 133605898084451)) (leaf 98)) (.fork (leaf 42334217707533) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 125908377215173)) (leaf 871577492225609516479488393296)) (.fork (leaf 85214097530891) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 123709085556937)) (leaf 110512261111943)) (.fork (leaf 53008689) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 51129505521691)) (leaf 56351433)) (.fork (leaf 1129071441495703231432567619656) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 443375084243)) (leaf 43432789811215)) (.fork (leaf 4587981) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 53332555702301)) (leaf 125909315919971)) (.fork (leaf 4506001) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 96211495673871)) (leaf 579)) (.fork (leaf 4522497) (leaf 792339658304644129070137147424))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 47832447000599)) (leaf 4309291)) (.fork (leaf 99517413531813) (leaf 53332555735117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [8] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 16084238292916330507)) (leaf 827006209981051255601953816590)) (.fork (leaf 1129066605497276867736515969096) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 99509359386645)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4588027) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 127007486189767)) (leaf 955748349207967563039883952259)) (.fork (leaf 64328477483107) (leaf 54483429))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 54843921)) (leaf 4506085)) (.fork (leaf 871577492225609516479488393248) (leaf 112706183602245))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 4588003)) (leaf 911196408632676376074215096368)) (.fork (leaf 62125695672361) (leaf 4440451))) (.fork (.fork (.fork (leaf 4374829) (leaf 62125695688749)) (leaf 807196751205625974773244248070)) (.fork (leaf 101716972740661) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 53221707)) (leaf 140200686117039)) (.fork (leaf 4325729) (leaf 451160662759))) (.fork (.fork (.fork (leaf 49796268086) (leaf 53332287348761)) (leaf 15976151900248694787)) (.fork (leaf 4309317) (leaf 29139004497941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 140203773255855)) (leaf 48934106603603)) (.fork (leaf 4292909) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 53598585) (leaf 72018481422339)) (leaf 132506789159081)) (.fork (leaf 58399683) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4211019)) (leaf 131407277777123)) (.fork (leaf 50601672770) (leaf 44025258081))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 4276569)) (leaf 141304224751809)) (.fork (leaf 68727329169461) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 56154801)) (leaf 4587989)) (.fork (leaf 647) (leaf 42414448713))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 69827109511223)) (leaf 1129071441495734758279361364040)) (.fork (leaf 47830836371463) (leaf 95115071168557)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 58219437)) (leaf 111610833232003)) (.fork (leaf 439213826761) (leaf 817101480593356630685620125706))) (.fork (.fork (.fork (leaf 4588021) (leaf 138003542139035)) (leaf 57731139264581)) (.fork (leaf 5014110) (leaf 4440541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 57809787)) (leaf 4587977)) (.fork (leaf 792339658304644129070137147440) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 1109271653573455062323789299776)) (leaf 4260105)) (.fork (leaf 437334549187) (leaf 851768033450251791294456725528)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 1138976170440675999679115264076)) (leaf 114912724066449)) (.fork (leaf 58384725) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 53926305) (leaf 118207768879239)) (leaf 110510650499207)) (.fork (leaf 69827243729007) (leaf 96216999387271))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 911196409186092210183895384112)) (leaf 123710025179297)) (.fork (leaf 4489679) (leaf 4358465))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 58039191)) (leaf 1138976170883411369896696709196)) (.fork (leaf 4497955) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 128107668906181)) (leaf 4399639)) (.fork (leaf 4489725) (leaf 13745036271623))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 53975463)) (leaf 123705863905425)) (.fork (leaf 35736342732817) (leaf 72019286777859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 4473337)) (leaf 98416693764227)) (.fork (leaf 92918464454791) (leaf 4424141))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 69825364418639)) (leaf 53331750412365)) (.fork (leaf 112711552868493) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4358445)) (leaf 822024830477183337389646970892)) (.fork (leaf 66526426865689) (leaf 39192829977))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 1105924)) (leaf 62128917192781)) (.fork (leaf 80814775779332) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4489633)) (leaf 114912455172233)) (.fork (leaf 57662313) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 54352341) (leaf 4506057)) (leaf 54680061)) (.fork (leaf 4276533) (leaf 4374793)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 4538775)) (leaf 131407143362735)) (.fork (leaf 4342091) (leaf 58384657))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 4407779)) (leaf 172)) (.fork (leaf 141304358985975) (leaf 4522393))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x229c0aa4be98f6a0aba5f3c01317cb0d7c2654b8f971e2e2c4e580350a8a0b6c173826303161a6c5c94ba1973a2a6c54b8ba097bf2f0c5de84f1103602e45cc4be39126195c2818bd516962d245a2856108262f8c5c589cb171e2d2c5a4826303162f4c34d83131726108c17383530a8a114413f813517bd2f8e16d8035073209fc173813517c32a945dac3a1176a07e25efc4c103f12f564318b4917a92f76137873b16662cdc4344bdb8b8a11a25ecc24703f12f5e4318bd591ae07e25e9cb8b13962b3c565826303161a6c5c84bd192d62f3e2ae89a6979b169c2b08413154a00d41cc827f05ce04d45a384c103f12f2e48685e305292f264a18bc9141e2844459849900ee112a5e4cb8910b603cc3c480771166285424c4bc79716272c131818b0d362e5a5e2cbbd09e202e45e28a4d05212f1631e881b0be12f0e31e8bbd84062f063f9824112862efc5e08a11142a2ef25e0cbc1056e1c5c3f9831f0482262403b8aed09312f06079844b10b62e2450788b315ce2ba424c89890c220c7c38b4bbf9426285c5dec9bf171222cc5ddc78910b52ee653b8990976f0b6c1cc841297672e3c0fe80ab102621bc39289bb1306140c5d983bb0b6e115c3548737024a0abc5a48b4b03f20b9c2a2827f168a04d41d08bb589821e425d9cb8b13962e3c5d7842305b60d4c131818b174a1a6c09a8b9704fe15141734bab9756102a5d8c893175f195c2818bad006a09fc09a8561174a104c1a9839908460b9c5bc8312975b218c2d388d70f222e8a5d5c9df0062176c5d4c5f1149a0a425d3c3dd09312e960b584510c2e13045d1c3a1168207e25d0c24300b52e7e4a08b9a973b18345cdc72707dd2e662f88a4d05212e5e5b88b75172b1004563873497272b245668b9188022dbc39a4b8f92be2e364778b8b93960cba5c4c68b0af12e1e2e58510970b1cc42884b8387fe14425c0c0390a212dfe4cc851096fb199c2884b7b845a14425bcc511126206ea5bbc511054a06ea5bac511087206ea5b9c511108e06ea5b8c511038206ea5b7c51106d606ea5b6c51108221daa5b5c511017a1daa5b4c51112e61daa5b3c5110c8a1daa5b2c5710bfd2d8e10985fe96c31bc42ff4b5f912a1daa5aec1fb0ed52d6e01e876a96b326743b54b578cd61daa5aac3150ed52d4e3f4876a96a312bc3b54b4f8ef21daa5a6c6cb0ed52d2e3b58837086d2d263b58293086d2d1e3b58761086d2d163b5898d086d2d0e3b58661086d2d063b587d5086d2cfe28881dd01b92cf6288838101b92cee288801701b92ce628889ef01b92cde3b5877506c92cd63b5843d06c92cce3b580e506c92cc63b5884906c92cbe4ab85fe965b121c2ff4b2b914217fa594c5650bfd2c9e37085fe964b0ec42ff4b23809a17fa590c39b0bfd2c7e2ff803705412c762ff899705412c6e2ff87e105412c662ff84a305412c5e2ff814b05412c562ff822b05412c4e2ff870105412c4621080dc961f03744c08844961b03741808844961703743bd83649613037421f8364960f03740738364960b0374428836496070cfc2ff4b0186ca13bc06e4aff86ca067406e4afd86ca241406e4afb86ca176406e4af981e20d9257bc85906c92bd6361836495e70d441b24af186ca22a40004aef86ca082c0004aed86ca0ed40004aeb86ca01440004ae986ca1a040004ae786ca0c9c0004ae588e206ea571c11d03752b8644681ba95bf07dc0dd4add873e06ea56dc06703752b6649a81ba95af06ec502851095ab06ec368851095a70d740dd4ad18376249c2884acf83760a642884acd837610b42884acb8376264c2884ac983760c2c2884ac783761f642884ac583761fd421b4ac3837612f421b4ac1837605a421b4abf8376235421b4abd87d60a8255dc08905412ae64a882a0956f18841504ab585920a82559c79505412ac62f78436955f0a3c21b4aad8eba10da555c437092e1daa554c4370aee1daa553c21b086d2a9621b82590ed52a8e0dd813710892a860dd88a310892a7e0dd856710892a760dd820710892a6e4ee82a0953305c41504a9791b60a8254ac5b105412a4e12782a09523253c1504a8f8c3a0a82546c2c305412a2e15080650bfd2a2615089330bfd2a1e30082a0950b0a8415385fe95070a843b785fe95030a8428985fe94ff0a840e185fe94fb0a841b685fe94f70a8400485fe94f30a8450185fe94ef0a8406a85fe94eb13f44224a73834e2112538c915108929be2f4884494db0a1c4224a6b8ea62112534c41d1089299e064884494cb19444224a638dd22112530c9b71089297e422872101b9297630f884494b7211407f80dc94b3211429680dc94af21141c480dc94ab211401080dc94a721144e880dc94a3211419b80dc949f211440580dc949b211427280dc9497211424980009493211409f8000948f21144588000948b21142ba800094870a8418b85fe9483056c1504a3f918e0a8251ec595054128ee11b82a094731c3c1504a3787aa0a8251ac00112762112519c0010c122112518c00105622112517c5a9000128b61f28000945702040004a2992960002513c6190001289600e800094471a740004a218662000250fc80700012876000888306c9286e000854706c9286600087df06c9285e00088bb06c92856000858706c9284e00083c906c92846000806306c9283e000892f06c9) (ReplayFast.packedGroup 6 0x359635487369ac7102c1a082d51a9b35342dd4d618156204c43787251376260c1a986c50846357e01d83bb11c60ecc0aa4d5d8d520eec6adc5b708ad35665788aef1a62351c0558bd51026140c43786570e4a0eec4dd88e30f9a055441883b30075355e418803a9aab0e645c680a29aa7238c0aa82ad1a9d350e43885e10f5a24645088a7713221d944b086b50bee099428a8a0f18ee293440a840518fa1c1c3e08a130ee60aac0348c950e9625dc54d8a530c8e28845ff8d4305e621c42f087ad142229dc4c8876512c217dc1328515141e31dc5268815080a31f438387c114261dcc155842b05ba185435189ed14f22a6c52985330c8e28845ff893f12e22b4c5528abf158a305460f8d3d1a59350e4838d4300aa2b4a6a8c4fb0d05353e4cd8c4f0cd1353602f884b028e1df428484289a9710a40a3805e9a930e1c0b64d4796e610045dbc89317162edc2b04d4596162cdc59e8b6b0389350e64e876512c2027421582dd064a27b455f8ac3158a30543d48c1f193e1c7a6a0c0f9123934fe5b98b7708021cd44498cb30b8a11a435c84130ac2235c47681f89a7b329c47c4d3b949a17c44258cb101d2118469cc9231a6f1ca4069857f138534d63c885029a6704d44494d31949a17c4692884a9a4301bc4dc8d210e112f0e5e1851d109534be5a0871d01f20e82696ccab089d34ae2ac8a9b11561c0c694c20d12922a1a5e1c5f5131e088c34783f11785349e4df88b29a4b32c42308729138615fc069892301d21c340fe85510b261df42848429028e017c2dd82d50d6625ac2ae8b99119e2efc4c489a7048233b41574d2389f606f2690c7ab05f9347e1e087769a3b30f40db4d1b969207e268cc2571a2f212c0e7877d1075345656a83cc9a23195c28188630e3a1b744ba89e508d2344439a8cb3197217142d3840108a22dcc1a984230625344e42f8a81057534465b78b7708020c4c5c5842305b60d4c1cc8451082615842d34d0f987e2d141ab86c705f625f43e38549186e2bec57f8b2095eb143c57a829c9a1b2a6c5fb89770419342e5e284610e52270c2bf80d3124603a44254d0999862622683c96b09e21184682c7291096270c074857f1246034a681cae7093134062ae873d052133fe074884a999b33345054cfd9942111c148803b15362fdc38c820c99f7326c15688a71872054267ccc3d18b6064c14e4ceb86ce33ac0d94cf7987e31d41798b2918b6008c301829d00de1b543d5870899eb0e1c1b04cf386e2051445a4ba798c221025dfca19174e2efa678cc2705720f025ccc3410ce615744b5873d0d662e62677c5c3108133b65758aef179133ae48981d499d32c0c5b2844706121efa673c35f141533965938b03166a2cc44908cd9113d338e3d5896c99c3319c1ef87190eee17b4262803a99bf0e1c1f94cdd8ab22e6a66dc91306e133664b687ab1401335e27d851a99ab1e145cd4cd385fa33463d581f4999f194c666c35f0025332e2f68cc994160d7c4fc4bdf80821c340d88bdf08c21ca44e1857f01a6248c074884a97a3293452785f113121acc5e84cc792d61572662cbbd09e211840d84cc3934e09025e1c1b110ee067c5e14cc1968a2d241d081f911ae03e265fc40105ce2e2c65ec2db073132ee6598734976b2d145a48bb49973098c16d8399082615844494cb788d217142004cb583fa02ac409886f0e4a26ec4c185030b4e2f54228835308460eec2db84570d521cdc09282ae9967272c34d4b8b9716062a5c6cb8d013532c640d8bc2977b02e45de4bc1913a2f025cdc25b173532be31482d0995b1e6c22d4cab820e21ca654c53903d5329e1c8802c994b276c3574ca3867a2062650c4ed0331327e48185d6993b09bc39d4c9b881202ca64cc9670c75325e17587ba992b11ec0954c93874a010a648c9a30cdd323e18c87ec991b12d40ae4c8b91921662644c23b0e21321e1ec8072990b03bc42b4c838a42076a640c37d002931fe4f586be98fb0d344134c7b89ee069263cc90d0bc531de141874c98eb105c0614c7389e62e7a638c1a1173d31be4848b9e98db17745cf4c6b84f62e7a634c747173d319e5cf83ed0bfd2cbe5978b9e98cb14d45cf4c6383ce2e7a630c38d173d317e0148b9e98bb275c5cf4c5b8d562e7a62cc33b173d315e40b8b9e98ab13a45cf4c53832e2e7a628c2b3173d313e5cf8781173931365cf80eb1739312e5cf81d9173931265cf83791739311e5cf89e7173931165cf86bb1739310e5cf8349173931065cf8823173930fe5cf872d0bfd30f65cf83f70bfd30ee3458070987318145cf4c378d16123c1b24c358db62e72619c3af173930c60238b9c985f26ac5ce4c2d8cee2e72615c321173930a65ce802f05412a6e54d8b9c984f2e7435882a0984b25a45ce4c238f7a2e72610c47d1739307e44c8b9c983b156c5ce4c1b874e2e7260ccb9f0d822e7260bcb9f069e2e7260ac8291739304e5ce84f9173d30465ce890f173d303e5ce85e5173d30365ce874f173d302e5cf8419173930265ce80c5173d301e5ce897b173d30165ce848b173d300e5ce89b3173d30065ce827505412ffe5ce873f05412ff65ce828d173d2fee2128b9c97f3033c5ce4bf7930a2e725fac65917392fce1828b9c97e31f3c5ce4bef92ce18ec06c4bed973e2e74314841909f20b443a1869297d718e4273853104aa)) (q (ReplayFast.packedGroup 6 0x2eb42818d5e9b1b31dc29981e514ee1eb4508899108560b741578d991afe283c526876512c220542028a21143e2a6c2b6820d0e96178468685f704ca145414b83fb0bf2185453c8a5310e2284c5f78ad31b1a350c3218cab01ed366e26681549a871eb451081e5143e2a6c5088a77132210ac16e856d041a24645078c77149a1d944b08815080a027435a88711a852e7e359805f173d368e16a86b29b1b35d4055881310de1c946c684510b4e351c1898da31aee35d414583bb0ae6108c256801b1b353636055881310de1c946c68353019a0eec2b98657095a1b146cdc4c70075350e6a18d9a9a8f2de46a382e69b47238c0aa85b3076612b401d86f30036108a6c6c8e302aa16cc1d984ad00761bcc6b7c6c50cad2f8626684569aff34cc3d68a2103ca287c54d8a1114ee264421582dd0ada08343a585e11942283c63b8a4d0eca258440a84051a1a21c4299864718ea35fc5a28b490362355c5f081b11aae2f545788b4b166e2ccc5778a1114ee26442fb82650a2a10ac16e861514a6293456982e71a8e2f8c1dd884b1ade34942f84d7f9a6635fc5088a770f5a26445078c77149a1d944b08815080a28840f28a1f153610ac16e856d041a1d2c2f08ca11a1a17dc1328515013a185419289ed14f2294c43885330f820bcc3238c7918ea2ffc1578d8d191e350c6cc80ab102621bc39289bb1b462a9455f8ac115862b145668ba5182a0d4c60b8d9f0626260c21185030de632ac6ca8791098207e423984ad110e35e438f818312e21e326cacaa5074230fc591884119ea36526d1ca5315a632ac6c84d8d9a660abc6bf8a1114ee1eb44c88a0f18ee29343b28961102a101464a8a2103ca287c54d842b05ba15b410689190e9617846508d0d0c2a29e452988710a66191c63a8cab1b1a02ac6d18813154a2b344378ba50e4a0d4c4dd8d3f0626360421189830f960bf41dd86c505f625f4471803b122e25b40aa82ad116e365458b8b190f7e2c043aa4da39956294c5088a770f5a26442fb82650a2a28840f28a1f153610ac16e856d041a17845698a0f18ee29343b28961102a101430a8a7910e214cc6c84d6f94f235bc6c84da1987e31cc4088d209b3f02ac409886f0e4a26ec3e68b0d161e2cec59e8b7316ee100439a88931966171423486b9082615845d685031062195c01d83bb11c6354c0aa839d03ea0bec4be87c702f2150c37c88b700ba27041cb80331872022c57b8c369b3315446cc4d9d8f561be26cdcc95193a24fc0f98add120d36663868d0b0361365e142897e9b2b05b41f38ca901ed34fe59e8b7316ee34fc200873511262eb46c9ccb30ac2360e2e2841308d21ae26c0c0ab102621bc39289bb13060d4c362842300760eec4718d8102a934fe055881310de1c944dd87cd0a0620c432b803b0776238c6a9815503ea25f417e8d81855a36026c2c6dd0e3933de20985609b1b15443868d0b03612be65868b0f1a6206c267fccff124535c66338888974f30f45d34d7f9a66283c63b8a4d14221eb453b89910eca258440a84051442079450f8a9b08560b742b6820d0e9617842fb82650a2a18544f68a7914a621c429982f318ea2ffc0d88d0b0e1a35fc15785510156204c4378725137635c45af8af9178a118439489c30afe034c6c683131306140c0fc84c108a21e441a98423077616dc471845702aa1aa439b81250b2623146558d9115a62a9455f8ac5074230545b18c7310961df441d8cf704c21ddc60d81ce9ae335fc3d68a2103ca287c54d8a1114ee264421582dd0ada08343a585e11a1a34cc0d88d0b0e1a0abc2a880ab102621bc39289bb1442079450f8a9b142229dc3d6899108560b742b6820d1942294c3238c751ae22a945668ba506a63614055881310de1c944dd87cd123a2cf469f886301f2140c4188d830741361618989830846140c36283bb0076238c0aa88b7055a083c17e897d0e1223b40fc84c10f220e8461f8b6318e636126b8ca0f18ee293450887ad14ee26443b28961102a101421582dd0bee099428a861514a621c42998ad300aa32ac6b84d9180aa03da6c7c97d05fa26e26c6cb0d161e2de461b87c70bce0bec489836107a214645a68603155230fc5b18b2300460a74625806e9b170e1c1624d899096181c5878b0d0b8609845e481cf04821b3c5e884291b0f0b540a3805f0b753616011806e9b07195c01d83bb11c6354c0aa81f500d625f417e8d81916e083a5cecc87173935fe5078c77149a28443d68a7713221d944b08815080a28840f28a1f153610ac16e856d041a1d2c2f08ca11a1a17dc13285150c2a29e443885330c8e35fc6998b45169207e42608c750362355c3c883a1154a294c02a8ad29aff32ac07b4d7d993a04526bdc9831375355e5788aef1a62140c32b83bb166e2ccc59880ab1aa6204c0fa886f12fa1c9417e89bb041e1f3445b8d56973f16ec16a4b9d87b61c4c5ce8139173d35e664e81f29aef27d46bac2bd171f05ac699cd3304fe00d45c78bc705b535ce60d857a9ae329e407b4d6f8156354c40981f510de25f40a488e305fa0554156820e9adb2c3c58687c70f0e112461b4d6b85fa083a6acca5315e22d246768d59131207e412083130982269c2288d6103fa164c6b184810ebe2fac4dd89830d8a1f1401d4d538156204c6a9886e9abf195c4188d5e9ad316dc6b3c12508ae) (ReplayFast.packedGroup 6 0x385e5538ad30cb616040e34e1589f6072a709c5b70776108c69983529c2312c43bb4ded8d521cdc09282af16622ccc59a8ba51bda118a5d7c6250f2e1aa42db8737077604945f182ae9c1f2f542814e0d8156204c43787251376294c7068a5316762cfc5b98de90802224c2c98b8b1566383c16d8bae9c1f0eec2db84570d521cdc6f74e0d8626260c2818ab3175937ce60b8c5b1be5382e2d384510d8a20c432b8bd51ad335a41574d678dba2f5c38e850301f2195c1d083bb168a16dc6b382ae9c13169c228817b149a18943cb86a90b6e133439b83bb0cae140c3628bd5055e17c442581250b261df42848429028e017c2dd82d50d6625ac5e0875f114e1f140aa82f50075381e0668d7706a60c4c2288d470b4d381605588130f2e16dc1dd8423116e35d401d4e038b6e1e5c11a4db9971a18b45e38db905cd33de67b889299e7134467985ec9c03212c3be85089bff028c2008b8b0c59367e35c84131b3d37f6651889b0f5e1cd26fdc05d072e2702690cb431a420b9c637839908022e2c16d4da198d61a946904df994a60c4c05588131bf2134c11a87970b6e0eec2118353156634ca6fccab30156204c4378a5306262fdc51e8a9b0b0a08346508843151637e46bb82150f2e16dc26683bb02aa108c1568353171e0e846398da11a42329c6894df9846a37d41dd88e302aa37dc20d8cab1be137de055881310de238c0aa82ad0ca61dc42a5820f1aa615346944df1855a17ac05d8d13194e26e417e897d03ea37c26fac42306a62e3c6dd83a105b6180c5c5840118de348465388111a2537ce2bd87769be32e946a78b0116162c426f7c125055e2cc45998ba50f4237b666f863e9bd3212c52685f1167e2cec5878b0d0efa142459184291bd137ae055881310de238c6a981550a960ab420d80bb174937a60a3805f0b760b545e886b3048225ac5e48bc1023e170c3af87a1174e33d667a83f29bcf0b940294d8f974a363c4b64de5995603da6f1cb7716f21cd41738893100a1b741fc8db09bc311a439a880507f12e5e26e826305b61ae41cc846905ce0fe42e28805172d36ee2288b8f0b4e0e845a18dba9bbf360c2d3845106a6195c21185030626218c6d9871c9bbb134c61e8b2303f2223c0c988ed00a6369c0db4dcd855a0e845b18c731b992e962418b1f026536a664d8da89aeb35d400d4d339a662e926bbcd7705152e3e5c786169bb734cc2604d6383fa164c6b18a1317821204683870d0aa20abc5788d0919d92e4626e8b909b5736ac4404cc1954a33025dacd33154a2ed26ecc97513ca0b9a6ebcb4516960e8444982e701f2279438e89750db936d66da89b89bab000c24286d29ba70abc6e8c5510e19373e5b38b6b062137360118d209b97319c5b28c71111233ec16f8dc986be152a6e3cc6112162ca431188411b8b1ffc6e1c4850005370665286ac9b7f0f043bb4b9f9b3604942c987c50efa1d7c2848bc1085225ac0a38b9e9b371cdc35484570766366a6dec88f00a536ee1738db991260e6467b4db7877203da6dac41f1a4624aa5d8c5b717620eea6d9cb7316f2100417388930b8a1b746d8c46917d727944ba4d69877635a26d7cd7b1b5d36b6503820d0546160409e4cb996962f5465c82e69b5f07f42c98d63142636bc2a883a30e1a2fac6d64daf855e2bc46768d0b1312090438689a7008212045f5875e9b5b341c5e0875e9b571cd4402872e9b532afc56180049b4f032c698c14506cd366627d841e9b1b36346cc82af15de2bc469881b09ad718e42738531011a1a1418185031062260c01d89bb0e4a09540818155046a35ac6a74da588460eea694cc991a89364622285b9040136365ff8a1f144214cc0f28d8d1b222a6c52980ab102621bc39289bb1a522e8c2c284a1041a25245434d2997fe287c510853303ca36346c88d289b030d7c3294d93959a2dcc5bb84010e6a364c4494ba38f9a24745528ba3159a3654281898306262dcc5bb84010e6a224c40286dd1a7f1cbc4ba8881103d2e8e0f0871d048e03e45d14d959a8611a435c8413154a2eb46cfc5611125350e26e83f90b8a20145c94d6b83ea25f44e28d6a9b232a6c55e85e11abf2a1c106858b0e361242694cd29088a16e41004d299b1a294c52681e510e214cc63b8a21143e2ffc5088a0f0f0a2e6c6958961102a101469482dd00162b4c5ff8a1f14422a6c6af8bff143e28843c28b9b1a5625844a38949195636426afc20d0ada124416e82650fa2162c5438abb154d2f6e2348b9187f217144028b909ab30a143184d21987e34826c7c0231b1d2ec65298bb09aff324c3774da1926e3682694ca9b0ada0f2c6944d8399720b9c5b888930ac2360c2004d8d9b1a2bbc57881b11a6234cc6c6889316922d146bf8a2103ca287c54d8a1114ee1eb44c8842b05ba15b4106874b0bc2343452980ab102621bc39289bb0f9a24746ac8aa5159a0e845d281f901f2358446b83130ac22dcc5bb841308021cd435c8cb317b535666998d8d0362342c3868041169635fc51081e5143e2a6c5088a770f5a264421582dd0ada08343a585e11a1a1f045098d5905cd36366998d7f1442079450f8a9b142229dc3d6899108560b742b6820d0e9617846868a53055e3664055881310de1c944dd87cd1b1a2a945668ba51ac20c4c5b98b7708021cd44498cb30b8a11a435c84130ac2))) (q (q (ReplayFast.packedGroup 6 0x2343428303106200ec3e288b7041d384e5458b209abf06c46af8e131a4a212a5eccbd903c134965268d250be1357e5778d5e9c272bc46afcdd31a1538be23483f90b8a20145ca4e0791262d2c5a481e10d72104c2b08e069773324c1084d2b98f228f45fb8a9b17fe28443c28b9b0ab234ac5dc842b05ba1a1c2b68e2e9a57156463c8a9b1a5625844de88e503be14a46af4e0799820b9c4f281f912ea383636e82469bf31c940814d739ae61dda70fcbad0a05387616e800b15a537c643185029a7b073c3368d3c9ae70e4c6b94d3d8f72073a70cc55918f22a6c37f85851c5f23940ef820c99ab156466a4de582322a1a57ccc8b121620ca6c6cd8d0ab22e6c3c287ad09c61edc0f288710a6631dc3e082f30c8e31d451e8bf71536294c5ff8af91b1a15645cd878511ee138c3db81e510e214cc63b87c105e6191c5118c75147a2fdc54d8de51c5e2b2455c8adb041a15b416e87d1154d38be5458e2f03622e4c055881314a6386c1dd85b70f2e08d422b86a909a61cdc43788e30e4a1bcc5fb8abf17fe2a6c56289bb17460c3460a8a3d0b0a083442185fd053e2a945668ac315822aac70c8d930626260c2818bb51b3e0abc23481250b26212c3be85090852051c02f85bb05aa18b469e8c9f1c4229340aa88a70ebe2f044b586b30be134f66508d3d05ea37c269ec0ab102621bc39289bb14a60c4c4c18d330d8a305c650803b1a7a32cc2e2840118ce37c464d83691c3a028c634824d1c3d34f605588130b6e1e5c11a84d319421cd4417889b1a7a326c1b48e1d01460b0402e83c305f60fcc4ff8879111e36845a64d3d8156204c2db8797046a1cd444d882f1956134c6508a53149a0d2c6fb86bd13d2106c16e896104be1fac4e98d1310f2165c69e8c8f0a9a060c3d484ac9c5f06c4055881310de1c944dd87cd123a294c7178a530156204c51e8bf7153616144ca892d10860d8c1068df91c1a381c6a383131566384c3cb84d30469381e5298e07042a02ac4098e0909a608d2706c0ab102621bc5298e0d1a8e0c4c6cf8db9156637bc5d988929bdf1c944dd8983193e294c69983530d8a108c1dd86f311c637bc2c98cab193e2a6c52987c5098e12341d9875f095a028c0aa8bc1185e25ac68384f1118a118461e8b231be61ca44e1857f01a62a9c32d83fb038e2b4c3208dbf1a261a4c5978c8b194e307c14e8d191416106c4fc850702fa20ca6f7c03b05ea05542d984ad13b203b470b4e0d9942294c70382150156204c7048e0d046937e66fc8bf7147a2a6c2c2820d194202ac4098b3b167e37bc6a385a717ee28f454d8585041a32843c88b7308022e2c16d8ab3167e02ac40983a117621e5c11a860309a6363a6f7c5030cae0eec2db84570f2e1aa411a873709a637a46f785929bf3294c1898bf7147a2a6c2c2820d1bf20bd46978e0509a608d2697cab314a62a2c42183131a5e02ac40987970b6e37d41dd4d2f846a2fdc51e8a9b0b0a08346fc82f50156204c43787251376260c2818ca11bea1bcc6978cab1636180c1d08b8f0f221b146ed803b1bfa329c6894dfd9b0632cc506884314a6344c55381f90fa2196c27f888f05ba0fec02986a3038e1f2c69e8ad305f60fcc43c83a91bfa19042564b1b94a60c4c4c185031636329c6894b1b93720bf4065897d122625b41b386d9162e2c6c4498561082634841d087911bb607e447681b69a5f2eb42814e2f89ba360c6ef83bb0b6e1e5c11a84d3156638bc6d98d2f1acd38be1898983175a140a6f2ca3d17fe2a6c2998d8d0ab22e6c3c287ad150e1c0c4b0894709c621c46f24af995f20c4c7178ac917862b2451e8bf715362ae456d820d0ada0b743e88aa697872a1c2c584a104ca3894248820d1942030414081b117860f4c5ef8e310aa20abc5988b33166e2f546b585031b5d38c63868d0a9c5f294c57c8313147a2fdc54d8e2f1c6206c45ef863909ce14c40468685060624747158551055e2ed466088930a0615844c1841313761ae439284691c52350c6508e2c9c632acc0d88e3114a62be418981b1156628f45fb8a9b0b0a08346508d630aa20abc5a283a11c521c944dd89830a062d243c88ddb03f1358e0d8870d1a1538c671884dd14a62be41898bdf0c72139c298808d0d0a0c0c48e8d630ebe31845918c3d195628f45fb8a9b16662cd46eb8cb908d2140c41885c5130610044dd8725020638a411a8ca1041a111c45584d30076258422c89471a2600ac6538ca3053a33d43d04e31855e15443868d0a9c5f28f454d8bff150e1c0c4b08947195603da716c585041938ae0d8870d1a1538a65ef863909ce040c11a8d630ebe31842ac8b9b164630f43c284d31c522cc45998b35174a18fc4b682fb12fa0fcc36a846310ca2102714c2af0aa21c346854e2796622ccc3754e25972e104c2b088929c47195c21185030626218c6f1871c9c43326c1b44b9384c62e2c6598b929c3f222408b846d05f625f44ff850d01b61a942e88b4c9be332ac05588130b6e1e5c11a84d310de238c0aa8df7083637c26d0c6031b41387665581831a25386e5528d3306a6195c21185030626364c5d64e19954a02ac409886f0e4a26ec3e6891d14a633045d682af0a06195c4c183bb062616dc22b87970d5208d439b81250b2637a26d8cc9b140d359e6c18b7316f237a420082e71126164c2e28db11acd) (ReplayFast.packedGroup 6 0x2fdc2d38cb511ae2fac228859308d218b41a986c508460eec4718dad153213742e28a4d0be2363451e8bf71a7a06c46c68c79147a1004425877d0a1210a40a3805f0b760b543598bbd19fa22ac4b089bd0d2a239267ecb2905e631d451e8bf71536083467e82f502aa30e41568c7102a207d40fc897d0daa33e269ecc791536030410688ab12c226f434a88e49b5b2a6c64f864d114e028c0aa8c2f05ea36b253ccd8d18f228f437f85851a1a15645cd8785151e1a544724e2d8362357c055881310de1c944dd87cd123a1f0463a8a530a06195c4c183bb062616dc5b98b771a76115c35487371a8e38b453c8ca51a7a140c32b83bb0b6e115c35487371abe02ac0d88a53102621bc39289bb13060c4c69d8b7716e62cfc59c87cd123a363463c8a3d194a0d142a1897d12da07d45d8856d1156161416e896109ba2e8c00589bd0936364c5638735100a0fe42348e07055e04942c988c50eee2a546928de911ca2c5c58c8c970abd34f669e856d1156161416e896109ba2e8c005849b1b262b1c39a880507f211a470382af024a164c4628777152a2c8c6f44d3d994a140c32b83bb0156204c43788e3147a2fdc54d820d17620bd40fa815512fa05e46974a798c8e357c2818657077616dc22b86a90e6e02ac529881310de1c944dd898306262ce43e688310362247463a8a3d17ee2a6c01d87c514f22b1c5648d3d024a0abc5a48d5717b134f65298d5f0156204c43787251376140c4c1831314f22b2456386470f9a20c401d87c505e606c46a38e2d149a17c465884610e52270c2bf80d3123a212c69d8b0f161a36343e08c750b2623143be87770a1220ec54a84291a56051c02f85bb05aa2f441208bc91a7a378c45b8b230f8a362253ccd5f0a06195c1dd85b708ae1aa4055881310de1c944dd87cd0362294c4c183130e6e351c716889710962ddc586891d1b1a2a6c53c8125055e2d246768cc117b209046d98bd109ba32cc16a89950e6a16ec02f8147085214243be84b10eee2a5469581091b7d29e65298d5f0156204c43787251376140c4c1831316e6100432387cd106200ec3e282f30362351c7168a4d0be232c42308729138615fc069891d03c201fc449804b05e2212c69d8b7916ee2c3c5868d8d0f8231d451e8a9b0b2623143be87770a1220ec54a84291a56051c02f85bb05aa2f441208bc91a7a13745d18db305ce0d1c440872f100a1cd40848a791646362661e85c310820d9c48980cb1bce2f6253cc777152a31e464b88e5077a09941838d1e9bcf064c6f34d3d8eee2a5461e8a9b132a35cc0e781890cda2c8c420836100060bec14280af0ffe022c6218d1f191234f26c9cd5f0156204c437872513761f3448e8d8d1536294c2008ad30b8a11a470382af024a23143bb8a951a56042468f4d4791262de42b08d47082538b63238d5f0a0638b43e2890b194a02ac529881310de1c944dd898306262ce40d887cd123a31d451e8bf715362ca46c98b291abe140c32b83bb0b6e115c354890b0e6e294c055881310de1c944dd89830626212c59d8b39161e2c340d882f318ea04942c9877d0a1210a40a3805f0b760b545e8824117921f1465285c3174e22dc0de89c109f612726c9c2af169233045ec8d93158e355a6c9ca531abe02ac409886f0e4a26ec2818983062630f432b83bb0b6e115c3548737112e05645bb81b11b1a0bcc63a8db309ba32cc2c287dd10861cd46c98841053a320c653852f153234ac1dc878d14f2362416981e29c5b140c5298d5f0156204c43787251376260c18987cd1062247451e8bf7153600ec71685030cae0eec2db84570d521cdc092859316522a646f44e2d855e2d246608bd91bfa2b1c0608e2d1bc5355e6f18585041a0a046ab4dfd94a6357c055881310de1c944dd8983062636cc6fa84dc97472b245d14de994a6357c055881310de1c944dd850313060c4c5878b0d0362212c3be85090852051c02f85bb05aa2f441208bc905e61f34418803b0cae0eec2db87971b1a1f0463a8c79147a170c5d386d512fa07d45d888ab12c226f44728c9712ba08d412e8de896370e1c0574d4796ee351a6fac5850dfe363463c8a3d1a1a15645cd8785151e1a544724d2f9872229c3114d479a8e2b1c564873505ce32cc6c7c39904c60b6a6c9c5030156294c409886f0e4a26ec4c1831316762ce4505841b04421b544be81f5176232943e288b71381351e6c98d4697632fdc51e8a9b041a3284055881310de1c944dd87cd14a6140c4188657130600ec1dd831305ea238c59e81551be7229c6a94d95970e2dea5f5c86311ae1c740fc8b4711260b9c5f586dc9b6f2adc6db4bb39b3e224c2b0841317660a7c6ca8b96976736a45038db91bdf30bc0514d2d9866281a692cc79147a23a468688e5115616344de4cb999162e440848d1e9c1318e42738531011a1a14181891d1126381c23489f90836194c5998b311c122c8c62d8c3d13f2106c505829d194e194c5a48b4516662cc42508843197234946968ab907421e446ed81f89a5b2a1c1708d2c9973210c3ee84a11126316c5918c3d16962ccc59889f90836282c329829d1082329c64182611a4a2ed45ea8cb905ce15844258cb308261df41cc883b05b6073c5c5840116de1cd41698def14f20ee40f14def950e0b846964e099a862e5c209856117aa349631c84e70a62)) (q (ReplayFast.packedGroup 6 0x11441a986c508460eec2db87971bee32847168bad17d611a46af80ab102621bc52983130b4e11441a984230776238c6a287251376260c362803b196a29e40d88d8d18f228f45fb8cb90bc21d2c10081df02aa34346958e1911ca13745c886f50b8a23c420082451b9623646db4cb99a8a357c055881310de1c944dd8a530626260c2d384510d8a00ec45b8e2d175a2fac234835308460eec2db879711c61f1465a8a7903623634179864718ea28f42ac8b9b0f0a32e42ac8b9b0f0a2a3c6a28d5f0156204c43787251376294c18989830b4e1144362803b1c5a0d4c21183bb0b6e1e5c3e28d8d05e6191c63a8c79147a1bfc472886311ae34f41b389130196359a65cca8f10c6235c63c8a9b19fa34f41b389130196359c4dc88e5055a0ef40aa8d0b04ca0a04462830719721dda6fbce2d17ee28f454d820d115625844de803b0f8a3634179864718ea2e8e63c8d99153223926ccc86311ae34f40de8d991acd343654a8777118a342a68fc1091a3d2eb65528bac9bcb26542508adb1bca347a69ecb231a79351652983131abe02ac409886f0e4a26ec6c68c79147a351471286ff0b0a34342ac8b9b0f0a2a3c34a88e49a8b29e40d88d8d147a2fdc54d8cb51a8a357c05585a708a20d4c21183bb102621bc4718e2d194a29e439289bb0f8231d463c8a531942030417a8155174625dc2ac8b9b0f0a2a3c17a8ca11abe36343e0864718ea31e451e86ff11ca325c4ae8df6974713745d18beb08d217142008c7119f607d44be81790a860d146974d45841a22ac4b089bd1a8a349454a8777118a342a6d2c8a70f8a055401d88e31aea3692702cb35166e2f8c1dd8dea9aaf224c2008b8b05b60e646ab82af024a1cdc35484570b6e0eec2118e1b06a636ec2284d5796962ed41734dbf9aea1b142118d1b1ad12ec665885f09a3711446ed8d1a97af2d1c5eb4d4598f215645cd8785151e1a544724b5588c232c42f84c9997ca27e26fbc0ab102621bc2d38bd508a20d4c21183bb0b6e238c3cb8155046a0ab44538df7083602ec5d28b01193226e41078b5517ad326661c87cb05fa25fc17d897d050a1f1c07081f50ffe353c0458b0b193230dc4cf8d449787229c61c83610daa000c1b382fb12fa0a1448980e103ea1ffc0658d4f0116083c64c81911a8929e671688630e3a357c055881310de1c944dd8d8d05e6191c63a8a3d17ee2a6c5298a79161a2c3c59c8b3d1a8e378c37f8585178608346b580ab165238c253cce2d1abe02ac409886f0e4a26ec6c687c105e6191c63a8a3d17ee294c1898a79176238947168bf7147a31d432382f30f8236346af8a53062629e45d88d9f01562a6c2c28363041a36fc409886f0e4a26ec529831313062ca464f87c50c9a229c4da803b1aea1b14211845107761bcc6ed88e3095a05541408d331aae11445c78d831b7232cc0518c2f1c0a2b5c3208d931bd1381639a8b6f0802224c5c582db1b7536fe5fb8a3d153616141068ca103721bfc52983131aee08546af80ab102621bc39289bb13062ca46c687c105e6191c5118c7517fe36fc54c8e189b7f2e6c6df87971c0a16dc26683bb08460d4c6ba8451171e00ec6ed8cf912162ca459783611416000c1b38dad05f6106c1428913033627e411087ff01962be46fd8d2f12a634842678ca302aa0e8455980b7186a20d419a8ca700a536fe5948c790f0a2a3c4728dbf00761b142288ddb1ace032c48983671aad35ae2d3845117aa2ca461e8c7919fa0a741b086d506ce0bec4be89130f8e07d40658c371ad6325c4728a8f0f0a2e6c2ac874b116e354c01d8d6f077535ae6f38bd69c63327c529881310de1c944dd88630e3a378c1b186ff1a8e169c3c8845116ee2dcc59f8b39187a31e467e864d114e26d43e2829d00761b54362897d0cae25b41dd86f311c612b40aa82810e9610042ac8b8b17361e1454788e5192e2e9430183a1154a30d45f58db30c5a32cc05187350c82364a6f1c4dd1746378c5638db29787363463c8a3d0dfe1614686855917361e14547869511c938965d18e2499f333e40fc4d67992e07e46de8099046934860118603137136f60c98dbc9b7f325c5948b2f121636fc5d383850b86098457c835713f20dc404c82fb0836244c11a8403099622d44a98dfb160e31f41d481229b7f325c6d68d89813208d26abcba7162f23b40fc4d33954a34ca6ddcbcd1b7537a636a897d0e120d8417d8589187a0e845a1802316c6180c5bd8c6f00dd364e4488060976302ac409886f0e4a26ec529831313062ca461e8c8b165e169c22883530d8a108c01d83bb1216238c5d8890b10c6235c5948c3d153616141068d93151e1e145cd85590e96055469787ff03f20a140c980030539364e54d8585041a328437f87c512162ca46458b2f18f2239464b8d3d06c2282c00183671b5a0bec20d82851226066c4fc82210ffe032c4198dfb12a6133c65180b7066a33f40294bb189ba2e8c5f5846907f217144028cfd053a282c20d89f90bda0fa42628b9499e7322c59784c5088e33ca67ec19317ad34f65d388ed17ad36b64858c8b165e0d84505800305f6106c14284030eb227e411087ff106637ec4a9825707522c1c63e8b1115ce048a53ccd5f0156204c43787251376294c53c8ba31c4a38b453c84dd04c6294c6af80ab102621bc39289bb1746260c4318a23147a) (ReplayFast.packedGroup 6 0x1c944dd8a5306263864712884b1b1a31e451e86ff11ca2fdc54d8585041a328406085e10502191c6af8a530626325c70282af1aee08540bd80ab102621bc39289bb13061f04716875f05e631d46d98baf1b7e049401d8d77042a1cdc6cd86a908ae16dc1dd842306a611446ed8ddd013208d270cc7c11c5a1d7c65a8db31095381668d8d611c09366617981b10f8238b43af8d9914262c344c4884b178225ac52685f10d660b546a385a708a20d4c066821502f60b2c01385d517ee28f46c68a530b76017c0a384290a121df42c98bab0e6e1aa422b85b70776386c6ef84dd1c322c3c32b850317aa31d461e864719fa2c8c14e836105f61f1c61b85c31416106c4fc86d512fa25b420182af0f6a12c454d8585041a357c055881310de1c944dd89950dfe224c5bc82e71a221f347058b3f167a2ce46958a0f1a3e366442581b10f8238b43af8bc112d629342f886b305aa16ec02f8147085214243be85931a8e357c055881310de1c944dd8a531982140c431871d1bea378a68fc03b116e080468f8d6b098e2e946fb810104ae114c6b68c7d0f652eae44b812502b20abc3038ced06b609043b189a70fae12041e28bab1bfb05fc4ad4cc19abe02ac409886f0e4a26ec3e6891d0cae0eec2db84570d521cdc09282af169233046fe8bd89b3336645fb8d8d14a6357c055881310de1c944dd83131306140c6f68e2515360a7c4ca884b14f234ac0d887c11c5a1d7c5e08d0712d6288c5268db3112636fc2b08be90076104c6868d5707662dbc7188d8319661cd468f84b10efa1424214814700be16ec16a86b30be138c664f8abf158634cc1b48d609b6706c45e0896b149a164c3be85090852051c02f85bb05aa1acc2f84d99947a36345298d5f0156204c4378725137637b47128c790dfe1a544724ded94a60c4c0d887c11c5a1d7c5e08cb50b2625ac526884b0efa1424214814700be16ec16a86b30be129e65298d5f0156204c43787251376363469587c11c5a1d7c63c8a3d17ee2a6c53c8e250dfe161470c88e5041a37b451e8d8d14a6357c055881310de1c944dd8a791c4a31e437f869511c937b66508201187a2c9464b8d5f0156204c43787251376294c18989830a06212c6bb821502f606c4179864718ea37b46af80ab102621bc39289bb14a60c4c4c1884b178225ac0d88a4d1b7e164c3be85090852051c02f85bb05aa1acc2f84ded807635142c98893175e15842098d5716e2026411a8ded16ca13145b88b2519162cbc1b086d5141632e417d897d08360fcc4ff846d13f2222428385ed18de1e4c229845f021a21e459a888f169937b6420829d070a14ac43280231bee37b41ab845705f616dc4ff83bb17c623b45a64d45978225ac526877d0a1210a40a3805f0b760b5435985f094f31f04716875f178206c45298313196a164c4b58a4d10961df42848429028e017c2dd82d50d6617c26fbcc8b165e20cc1cb85069c5b38b46fb8d4717aa0abc2d3845106a6033410a817b17ee28f454d8a531abe02ac409886f0e4a26ec431871d1bc6161410686ff036234ec53c87cd1b1a0bcc3238c7518f22ffc6a280c10bc215645cd8785151e23946f288c51c16049401d87370f8a1aa43128d989a8b2a645298d5f0156204c4378725137638b46fb8d4710c61c745ea82af17ee28f454d8de30b0a08340d88d3b14f23634179864718ea34ac6a28a53102621bc39289bb10c61c746f186ff1a8e2ddc5d68db319661cd42d3845106a6033410a817b132a2a6c5918d1f1c6223145d181250c4a35926a2ca3d1b1a294c6af80ab102621bc39289bb1c5a218c38e8de318f21bfc34a88e49abb0d7c41f4df7953237da5f4c3131aee08540bd82cb004e175444b8be90e6e2f8c6ae4df797ee28f46c68a531abe02ac409886f0e4a26ec7168df71c4a386463c86ff11ca325c1008d2b153616141068ca1037235141898d77042a29e40d887c105e6191c5118c7517fe30f45918ad9147a36345298d5f0156204c4378725137637dc7128b23187a31e437f88e51a56367c6a28313130629e40d882f30c8e31d46ba86c5084611441dd8ddb0b6e1e5c6b98d670196244c1b38b1710812b6601d87c51a1634341408ad915b6379470288c5055e049439b86a908ae16dc26683bb02aa108c156835317862e3c14e8dcd194e008c41a4d0d97ee28f46c68a531abe02ac409886f0e4a26ec7128e19164630f463c86ff11ca325c1008d2b153616141068ca1061a367c179864718ea2ffc6868aa5157e2b1470d8b93176a30541dd862d055e16dc22b87970d521cdc09288c50eee308c051886b053a0d9c48980cb1a420e843c88ddb03f236f46c44d0d964630f464b8a53102621bc39289bb1c4a210c4ca83131aee08540bd8a9b1b0632cc5db87351a3e23144498baf0ac2104c6ab8b71195602641dc82351972210414e852b10ca329c0118ded08ae16dc3c683bb1566108c1d08b8f06a532e61b086d506ce0bec4be891313fe25b40658d211b7a2d345988b3517492ede5b78b7508022edc1734d1f9a3e1dda6b9c7251376294c18989830d8a34cc6df8bf7147a2a6c2c2820d0c9a36941408db9014630bc6b988c51a1535ce4ca830d17ee2a6c5298bff14261ddc6b98c230af630540848c0315a619f40e385810dc937de6a28d5f0156204c43787251376294c18989830b4e)))) (q (q (q (ReplayFast.packedGroup 6 0x27fc06589b900a6348415683a1169a05546968c3108e6001421784ac97af38b438c8c7505e6357c0d88c8107be2554530808f1b2a36fc01d80ab102621bc39289bb14a62f5c6cf8e2510861b5c59181b11536355c20d8bc70eee23146854bd7902621bc39289bb14a60c4c4c1850317ae23146854d45918a1dda670c05305ca07e25c6c2630c593586653852f156a149a68dcad50cf6028c6158ab50799355e61e8a0b053a329c2978ab50a4d2f1e5978ad513f205342f68beb0cf62dec5e38ab50c5a355a683ce2d0e3231d451182f31abe06c464083df14c236546df803b14a60c4c5fb83b31a0e327c055881310de1c944dd8d77042a32d4712829f1a5a346a683c1b10f8238b438c8c7514460bcc6af8c8107be29846ca8dbf00761f143af8bc11a0e0ecc64f80ab102621bc39289bb14a60c4c4c1850317ee23145eb8e25053e34b46b084511bb62e325ebcbd719fa33826dfc0ab102621bc39289bb14a60c4c4c186c51b7e351456a84511bb630f46f784511bb627e40a68bad17d636926abcd151856028a6a2cb290eee23146854de98326200c4954da58eee23146854b8d95aa2b245c68c9f1b4a229c6964b8d8ebe2f0468388c50eee2ca461e8def029a27e4449856108262eb45ba82e707322e345f58777118a341c5e0875f1b4a229c6f44def8836282c14e819303f12fae59785ed028220ca5d6cb7b168e07e26cace2d0e3229841ef8c810362357c3e082f30c8e288c63a8bf71b2a2dcc2008b8b1c1600ec5d6884b14262c344c48a4d0be22fdc5298c9f1a8e169c2288353019a08545b9840117161f1424683b30ebe2f044b586b305aa16ec02f8147085214243be859317561cdc6cd86a908ae16dc1dd86571c36377c2818beb09ba18b414f8dee975b2c8c6a38b3b16722eb422b85b70776195c28188b71382088420d8a0b187a33f414e4bad909634ec5bc8b3b16722c343548737112e2eb409282af19da09045e882d50b76017c0a384290a121df42588d450eed365659186471abe294c1898d77042a05ec6ca8e2d0e3202ac409886f0e4a26ec4c18dbf007622dc2818cb5112615842098d5716ca2fdc5118a611766319c5b88e2510861da421a84a1175e023c4aa8c811b1a0bcc63a8a3d15362ffc5088c3d197232ac5cd84450ab22adc54384bf14ee264464985f7124a0994478851505fe1bbc5ef841b1416194c1ba829d1a42329c0c9844f169a01545da8ad29c2734ec4628b290eed378e69d8b7916762ce45d6c8c50eee351661e88b71bf60f0c11082fb083627fc50586531a89382e6a385a708a2212c52685f11a762c3c58680ab102621bc39289bb0f9a294c41886c51c16218c5d686570b26231438e8beb07761df43bb8de30c5a238c284829f187a2ca4214814700be16ec67e82d5053a2f44359800306ce09044b5828512262f245e087ff01961d7c69781551bd2254c57b805311860eda6f4cc9f0c9a37be6f78a069a8b34846a2892b1c4e014c5af8b4c9a8b064c6a24bdf956e32ac61e88b7110a2c844d48527194e0a746d389b89973111c5b88b6f19720f0c11082fb083627fc5058653187a0a740118193169a2cc459988b7041d32e665588b71382328c65c8ca70326149c5598bdf1bd132e661e85b904021e1414e83671972244c11a80cb0dda103c647805297bf07e46ed87909a8b2d345e6cb311666083a679c8b719e52ece055881310de1c944dd89831b7e00ec65a85031aee085464f848d07662ecc68dcd611b36346c09282ae9b73319c2238b65111136565298d5f0156204c437872513760c4c4c18c7505e606c47168955011e365471288431b3e1c641ef8c811b722c8c0d88e2d07be2f340d885931abe02ac409886f0e4a26ec5298c750c8e0bcc3e08d8d1c5a25540478d951096389442184a11b3e1c641ef8c811a8a2cbc45b8469147a2a6c5ff8a110f8a33cc2008b8b0b8a18b46598bdf173615647098df70bda2e1c33d89b10e6a028c6db8bb09a8b35143af4bcd8eee23146854db980761b142288b8f1a6636e45db8b231bb630f46f481f90326224c14e8bcd14160b6c20d8b8b13f2100457c8b2f0bda16bc0b780a311222acc2934af98eee23146854de9987a37a41d080230539384e61e89f90836282c14e8ca70a5e2adc2934bb1959a2adc543852714ee264444881b5154e137c2134bdf8f8a2cbc61e8a53062606c45ef8a3d153629345ff87851762118439489c30afe034c709841b018e132c5058953053a21045838ca70a5e0e142e185c715f21b1c704897d186e152457d8b2115162a1c170844e9c271e145978c3d0bd622144fc8df70bda0e1426784e11362371c39a8b0507722c4407b8afb1c253656055881310de1c944dd8a530626260c28185a708a21b145eb8cfd19c223146854ce1987a1c6401d83df19021ddc5978b29053a0d8450582fb083616244fc8ce11bee36542f64e2d95321f04716875f178225ac0d88d5f0156204c437872513761f346c682f30c8e31d451e8bf71536294c5268bff142634ac6cc8ac7159238645868b0f16722cf46a385f11312212c2d386b308a20b541a985bb019a017c10a814702f610a41658509004e1df42ea85931c162eac39b86a908ae16dc1dd86571c46140c37f858517aa083415780c105021ed401d84b1173e35ac6f24e199b32357c055881310de) (ReplayFast.packedGroup 6 0x326c6964c9d993a221a738cc9b000939be652805c9cdb32941954c95992a0b5a735cc9508c539a664a87a09ccf320435b4e6598f22482731cc790be5398663c88389cbf290c2594e5d982e02d272dcc810759396664f85ac9caf327c1254e55990e04a2729cc810065394664e801e9c9f321c2aa4e4d995e1352725cc9b094d392665787669c8f326c3f24e4599360542721cc9b0621390663f808a9c7f32942684e3d994a270271dcc9d10d138e664e80fc9c6f32441db4e35992226e2719cc91041d33d664880529baf31fc3114d63992215ba50dca1b089138a665789c69c57321c11e4daf990e057a6b7ccaf0bf536b665780da99f332044f14d9399020d12692cca513b133ee63f82e29a7b32940f44d89994a14da5c9cca5071d373664d81be978732bc3494b17983220726b3cc95081d35ce65580f695b332ac2934ba3994a1ab2718cca500553436655878c94f32aa441a4ded98f223925eccc95120d35b664a82789beb32543a24cc1987e01ba68fcc910dd5344663a88209bbb31d427a4db398f206ca70ccc271c3136965978da49753322c5d44e05953608325e9cc9b17a5389e6488e26979b32445e64beb99162faa5d3cc85174d373e64d8dce9743322c5d04d4f9936353a625ccaf189532d663f8cb498772c1461d4d1598523452659ccaf1965344e6558d129c472cac7114ddf9c36377a5cdcb9b077d35ae5978c5d1b4935660aa88e310dd36e656a8b35166233a46dc8d590819379624285bc9c33322c02d4d8799b22e926cfcc391b3d346e5df855d1a360b540d84b99990e1ee265ccc8708f13826704835b0ec61f5c1e2817f0362256c5df855d14a2295c1488cb90be12eee69c870d109607f42a8859317761df41208509173210a46c381b099df30f4642823f19dd36664fc8d2b86be1ce26dbc875151a34ea5d5c4ad10de1bcc3924d27986e0e1c3e34a15992a0432681c611056e112c6818a151422349a681cd03175537f63b187d7078a37f25c5c17b1a6708546bbcd77019a0d4c69982db171611446db85a69c132f54303884a95f30d4c2114d39909634e46624bb18d0a02345f4c5311ba3139c31c8dd097ab056450eca1d17aa360c5f44db79b060c4a50ecd4717a93746020870d17a1342e685870d0aa22bc41574bc5978a06c2685cd0b03612e5e35c8b9708d12eee67682ae9987330c6e88bba99872bbc1574bc588c22f125ddcd0b03612e265dd8b889c372b245688e1a976b2ed46618a1d14222f7a5daca19173626225efc9bf17912e6e5cd8bdf01ba23841b24bdf97be211440780dc97bf000447d836497372e6c5ef80010b9e0d925efc845067203725cdc0dd02ee0d9265cc0310e792ebe657829a977f33b41208af115de19cc4d388cf177e26225d9cc2f057e135266ec2b9152a0f0443a8a750f0a37bc66e4da5991617b26f7c78b11d200aa5e3cc950a79367e64d8b37166204ec63687e49b771e7c2e18e069a6711446998dbb1125381e6428c3d18f2381c41c4bad8c0e0d6a6c1cad1159e2b2c6c14d57990e232a5decbbd0521389657e8aff0b5532c663f82529753309c0848a8d043d33160d88461198a32c45d44cb58e4631244a94bd7934e16826dfc9610e062a1a67ecc870b3533863e689ba9b371c944374d559aaa0b9a711cc851c452f562d3845106a6033410a817b0596009c2ea88970f6a1cdc15786a917aa115c28185b70cae0eea5d5c0f30896216c4598a0f17112e7e5528d839b06350e5db8cba972f350c5cb4b918e360ef25e9c469153a2a845658acf17a62e44316829f014630bc0df4d4b9a9616ea69fc4010e6a201469f4d1b86821cf41484ccb956a03da6b0cb2f191620ca5cacb3516622d9430787be997b2b445e98cbd05cd2f3e0fe859297a3342c0d84b99961e2c341a08b9917a2233c1488bbf0e7a2f3c4c44cb380c230344004b8b96ee2dcc1318b8b19662e5269cc0e91a71384e24283769c0f33344204e238fe22e9a625c431189624a269dcc8b184e2174610857a9bc730f44208ccd1795333e5e68ccf1795382e63f8a2905c5341e64d8b371662353c4e08d9d9b3a07d26cacb85010538b6716808f0e3229844aa83df190206c46af87c105e6191c5118c7517ee284c6ca8ac71a0e2c345bb8d4713121cd42d38cb308a2098c1a98e0b019a00ec10a8de315922de417380ab102621bc39289bb0f9a24740f0807f1126012c17883471a8e169c2288353158e2ddc39a8d3b1536294c3b682a3053e25841fd8e23100a251c46083bb07f216dc23487a708ae381c35482af0e6e049470988c5187a35843bb829d165e346c6654de39bc6212c5868b9f05aa16ec02f8147085214243be8593193e1f141d9875f1a5a366c5d54b9f993e29342f88bd10d6609044b58ced17820abc3af8b9f041234b26f1cde31a8e2cec59c8b0f161a22dc4e083c304420bec20d87c70ca62f341578c37024a1cdc35484570b6e0eec32b850310c6235c67e8ce09a0f341c716871918ea288c32382f31abe06c464083df12aa29840478d951b7e00ec52983130156204c437872513762fdc5eb8cb51c4a0a7c42188b7164630f46bb821515aa355c20d814d175a30f45988b33041e032c4898d6106ce0a725d6c2af024a1cdc35484570b6e13341dd857308460d4c2288b8f1bb62eb45ba8d61053a0d841b382fb1226)) (q (ReplayFast.packedGroup 6 0x3e0a68ac5e11a293efe61a8f829c5f13747174fbd954a3cc46a04fbb9bb63cba7dcccff1a6d36ae73b8f9e9c771ec471d4e7b9b0a2f6e5ed8ad1159e2b2c73d8dd916e22dd46d54fb795462a7455b84be9f6b294c7a08bbc9f3f07f46e985931a9a3e7a7d9cbbf1d8d3ec65298bbd1f56296479c8d01177e35946d185931a993ea66a58d651f513ebe5828b0719612bb65678acb1f5b2e346ff8b6f1975296e7d58a5b14b2294c7d6827d1e7234045eb4fad9f5629645298fac97af2f5c576865d0ce6058a576cae915da2f227d6cf3917813eae5d68dfc9f53164c7004fa79e723b327d2cc5b1ea53e8e4b28f7a9f43316c591826104ae3d4c6648d609f3f294c68d4f9d9e8634025edcacf159613745ed4f9b9f3629646d14f9b94a62ef26dacc91187a36d266ecc8b194a33726e3cc85187a371a6f1cb2b190a378a739c059093222cc4c483ab1ce52e2602c8499116619740228b889f33309c64583930af5379e25b8c911bcd3e5e53b871b0bee264253ccc010b0227ec53c4f9598061604372867c9ae32b540a289631ae13e4e53b80d1036a26427c8ca7712b224944c84f8f94ee18cc21589909f1b30042c686c914f13e2e53b858d0eca26427c4cad50f5611b46b84f8796da1eac3a480be9f0b30040e68a789f0730040dc8a789f0329dc14b89909eff2b5404f8d7099d72b543188d70962f2d9c0f78b16976730945d94c79965632146318b03187a31e4338849f10d633ac14e4de9987a321425b8de89b972b543078dca9efb2c1c63e82e89ef72c1c63e81229ef32c1c63e86369eef2da465685c09eeb2da465681869ee7323c599873299e32a5c6458cf09ee3323c2a74f6f991a21326bfcaa31afd2ee65518bb89edb2a7465088249ed732240494f6999422ce42ce4a4798fa291c1554f67984e322c37b4f65984e322c02d4f63984e322c1e04f61984e322c10f4f5f984e322c2bd4f5d96d232b44754f5b9906042a7accc8b165e141a7abcc8b165e247a7aacc8904313d4e61e8c85108134766428d1c9ea330f4642892a95eb321461e8af49e9f321461e829c9e9b321461e850e99272cd46498b3f0ea93d2e02c8499116619cc7394c3b97fa1eac3858c3a94972ff42c88c3a97df292c5f74cc1955212142c78cc09e932aa43d5870919813d1e55483d119813d16554815719812f5642581cf17aa181c3674bad90962f545d64da38362368c2f84b5596aa06c26fecdfd03613d0e0d882d506813d060d8846109e13cfe148875f0bb612025e0c2910ebe1cf45e04f3d8522176c0974d8f9b1e0b9a79dc2e7068e0bc25c7c3a100761e444184af987420c4c5c78af89bf30e8401d8b8f0d8934d669a83a09a8335041d04d75862600ec6ba842297c30c4c2288af89af735ec1894bb197620c0c1894be997d209540aa4d3382aa34cc5f04b8b9716189411a4dd1846a37e46e84d65855e35940924f39806217c279bc401014617143d34dab9b5610025c6cb8d014535de6bb857309593cd637984ac9c1b224c70681f89b0b36144494f339126012c03f4f3191ae07e26edcddb03f13cbe01d84510d89287601d88631061384650e8e10954f1c6c4c38aa6950f1c6c2c58a869e5b1c6c1e74f2b8e360f8a794c71b00913c9e2c0865b154d30562c0837f18293c962c082249e4716044d74f218b0217e278fc58101493c762c0806c9e37160418d4f198b02025a78bc58104cd3c562c082329e2716044294b7b828a1f8c5bd4b4d828a14645a64b21828a11ac5904f11828a192a787c14514113c36242863502413c2e24281d3169930de2428751186d3c2624283229e0f12142064f0586be031c61b4f0386be09aa780c0d1029e2a1a52ec0d10ffa297277fc0d113153bf606882169df703443bf4ef992b222fc5434d1592b212a468a4ef792b2091277ac9590cbd314628b823918a12c4628b850116213bce28b87a49de3145c0ca4eef8a2e2402776c51713593bae1c3858916f53ba61c3847502413b9e1c387591621286e1c3878714353b961c384d89dc70e1c3504ee1870e125276fc38708053b76319825114b93b6e31983429db318cc4574ed78b1a08c468a4e058b1a22ac7024ed58b1a1db2769c58d0cf13b462c689389d9f1d7c13982ee9d9b1d7c20584809d971d7c4b58bc09a07262432e83ab02c52f5e4c4865d17ae340a764c7ab117a2dea763c7ab00222d32762c7ab127a3142761c7ab0a922c82760c7ab05122c4275fc7ab0c9e30da75ec7ab0fdd3aee3d5843a9d731eac0d44eb78fce345275ac8c11a293ace3828d149d631b5c68a4ad381c62b4a757c51515a53ab61868c149d5708bc5434ea987962a1a753c4a1150d3a964f8882a9d4722e44154ea18922381274fc7c91c093a762b68e049d3716147024e9991ba297274bc17514b93a562648a5c9d2705345bd4e91861e2dea747c4a516f53a3605381209d17213c5a64e8987ae3142743c88516413a160d68b109d0717ac5884e8192362c4273fc075143539f62f38c369cf7207c4ba4e7983c2247273bc813015539d6205812e971312e45c44e73919e2e261ee8b88999f32446674cf3994a33ca6f7cca51bdd341e6528d069b7b32446de4d2199223482672cc7919c936866488aa916c636825d9ccaf1765321e6438c2103da14142cd4ccb9956332a6fdcca51bf534be63f8d2e9a5b) (ReplayFast.packedGroup 6 0x41de8398ca715322adc56c50759a9641bc42186ff03fe31d45949073194e2a646f68a8515b141ce5998b31205a38da838c6ed1ae5417e82e90211532404271cce391ef541be8049005172e2f6c67b8e011c1e164c0fe8e771b3635ec5b98b771c5d37265688fbd2062351c6bd8d9b1cee07f42c98e011a96414a811ca3914a2293c5788aeb1bda3634811505da0ba360c6a38dc9206235ec6cd8e7703fa164c7008d4b20a5372682e8cf7175a37f46a38be30776360c5df8b4b1b9232fc8298d4b1c02164c0fe8e771b3635ec837905d1b06351c8298d4b1c02164c0fe8e771b3635ec5d68dfd177e41a482f905d1a8e33dc5a58dc9197e363c5db8cbb20a6352c700859303fa39dc5f183bb172e24b44ca8b951ab2037c7188ae5152e3d8a837cfeb04fa068c824901901f62e546ac506d951a41ae0848f62972b2c0c64f8b371662183c6a7888b1e0e127c5ca506999ee2e5c4ca8c21152e3862833caf115de2cd45988ce91e0e3a026e4cb4b20ba33dc6c78d471b062b1c65d906320ca352c8295065975a37f45f183bb193e2efc5a58af115de38047f5859304fa068c0fe8e85209239dc7878d9b1af6406407d89cf010a356479a8d5518da21f462f861b175d418e54b8cf7175a37f45cb8995177e418c6508f651ec630346058eb1150a2af474d8cd51a0221d479c506399ee2eb46fe8b97132a351c5df906320ca2f8c1dd8af115de414c6a58e010b2607f46e48e82a0cb40642ef904918423d92831cd471b0635ec6cd8e7703fa164c7008d4b20a541862f08ef0a0bf406482ac5df209141768049005177e2d2c7078fbd0cae37641dd8d5b20ba383c32b83bb1ab6415459c8fb120a635ec6a58d9b1cee07f42c98e00a0bb402c2ef81a31f62414c6a58bad1fd637f48248e011842164c0fe8e771b3635ec5b98b771c5e265454b8f64a0b710546198eb09de32fc45208e9aa06b2af4758505998163a6a82ad05503fa39dc6cd8e0f0cae0eec6ad8b4b201240147de8dd91f6235ec5b98b771c5e41540fe8e771b36383c32b83bb1ab63ec46bd8bad1bfa2ddc5b98b3b20a22d2c80490051f7a376464f8bbf166e2cc457590591a023ce481a905503fa39dc5d68dfd177e41646808f39132a414c6a58ac717ba09f47f5845d19e140d665d8cb7206a384413e904901f6273c0428d591e6a3bc45c65035932a2ddc5b99035206e192466a4bdd9b36383c32b83bb1ab63ec46bd8bad1bfa2dcc59d8b4b201240147de8dd9193e2efc59b8b3115d6412407d89cf010a356479a8dff1de3353c237839d1de2362c71c8bdd05b23de282cd05503fa39dc6cd8e0f0cae0eec6ad8fb11af62eb46fe9051169640248028fbd1bb2327c5df8b37166a40f4708827d209203ec5f8903f093e37aa81ec99516ee2dcc81e5057a096363a82ac59320a1412e8258cbea0a72efc8278cc6a0a32efc6638e011a96413e6d18a4d1fb141366ff8b8d20972b1c65d504993be3cfc7669047949a3ce2822c8a51eb1410e59a8b312083127c5d2503f948225dc74d503da07a3d8c7b38a7f151a302c74d897719a940f64ca903d125a265452089771d3638c46098c0b15ca3d9465d8a811ff232da81eccd5151a04247b28cbb181a302c65b903b81823a6c81cca851d6140de54688751ec540d649689951c62182c53a8cbb1ec63d9c65b8a81181a3ac2819ccbb196d40be55b8ad89b9339dc64f8b4b166e2cc46c08dc91a9e3564433902f1aa940c65a48b4520393f6e5998b311c6e11fc6b1502f96662cc4338886b1c6d334e6698e3299bb295c51d8a95184e337452b8a5514762a546138a7114e607fc7b1821d02860c1c77a8bff1f1e2a1c313902e99bb37b434386f5137a3bf477a80911eca337460489491fb540be4a48e30a05b369c7a7502b932a2a5443a8f62a0533e242868daca04f383c496899519aa2d245a28f6308ba29d47188649173e376c69a50259a963d0a808ca5714aa2bc4575901119aa28ec6f687c12047289c739502195e233b45758b899a06284c50b8a191711407e5528ddb171d4076552901b9bb634d280ccb491f75404e73b8a5714aa33dc5cb876915e22bac8098a3b146e3354739812709a6380c5168d67856a1bb46b350179b2e31d45e6501399ee2e5c37f84d32026380a80acd4b179f39dc5e78e009b5736ac6bd501388ee2a646f6501194ae29545788aeb201a28dc807c6df1ce5403654781271bd93ef68048b49168a3ef2805d00916923cc450e500997a233845d88d9b1b55401e6388e4aa00b39e45a48e0ca00709847a64cc196c601ac660500197aa352c7cd4e39966e2ccc71c4fff968234d27fecfab14b2294c79c8bc09c37386c5db85a69ff7360c2d34ff98c923ac27fbcc631e993fd62678f589fe723b47a64ff1968e376a7f7ca5314b2368c5de4c57982e317462b8feb17aa2a347f6c3931ec13fae7088e009fd32dcc7404e579b6239c42178e569fcf368c5de4fe5979633347a74fe38a4622dc1568e331a9e1ec46944fe19e862f027efcdd91b093f763058b929fb733547c7807d1b7d3f667a18d009faf2adc7534fd5889a0f7c7e9cf391a013f3e7a18fce9fa32d547a08a4d17793f3e5e08fc51d953f365938c6319dd3f2e73a89df1e72293479e4fc99426285c7e3c9bf1e953f165268da2976333845d88d9b1f8739dc5dd4fc19122))) (q (q (ReplayFast.packedGroup 6 0x408434a8e0f20a6352c700859303fa417c79c8d4715de2bc47408d9717c60eec67b8b970dfe404c82f905d1e71404e66a8a8f201a2a1463a901317ba389a816d02d1c4d42261308bd499db3d3c845cda71a3d36666cc8e4e94df29bc6098cfaa0bb383c67b8b97125a2d2c818905d1b1d2f767078cf7172e210c6538ad8a0bb41743058cbb176e19245d1505d9c1e33dc5cb892d1a49403e5788aeb201d4196832905f13be2efc8298d011e7a352c810907b1fd5421e73b8e0f1a8e2f8c1dd903119ee2e5c81f8bf91ab2229c843506d818225dc5db8cd520da32ea832cc8b1c1e351c5788aef20ca3b9c0f88d92a11b32ec3248bb6a0cb322c7078d4715e22bbc77381f11ca616d483e8e0ea0c7308c7b25015952e3d9284cd05321322f3c6a55099a13240548319016a1332d2c80490051bb2414c6a5906f2132419432b83bb202a418c8468a5320ba325c64f905f177e2cdc59a8e771b3641446bd902b1c222ce4805827d17ba4124830908aa13307f42c98e00a0cb4054831908d14a6417c5df8b4b1c1e40c46a38cf717c6363c1dd90172032414c6a58e0120ca3fac2c98cbb04fa07f456390491cee32fc07d9098a02f068c7f58d4b20a5405680a8bcf1a96414a80ad08d20ba405480b90531a962934527905f15e233b479c8e751a06423c0fe85931c01360e6cd8d830b25423e73b8d9b20561a548055017a02a2d2c80490051bb2418c8468a4d149e294c82e8c97193e417c5e88bbf15e22cdc5988ced20a63ce46a58e7520de340c51c9017211e3844828501783fa2eec6a28d7b121641245f88e9b1942405c844888b2106353c3a58be89b0739dc0fe5015a0ba327c70790699a8e325c5788aef202e3a02831d063179e352c8295063a0c607f42c990531c02352a831d08d14a6418c82e9069202a402c32b83bb1b062d2c80490051bb2325c64f905f177e2ccc59b8b35166239dc6cd8d7b16722dcc5bb8e2f132a37ac6058a971ec937ae81f8e091bd602ec07d8d81209204b47195015a0c640ac6cd901520a541a66c18b4b201240146ec905520a630846a5906f132a2a5c7b250639b06423482e8b4b1c1e351c67b9063172e363c5db9069197e265465d90531a9638042c981fd20aa4064058906b1cee2f8c1dd8bf9172a3562835d03f1d36335453f906aa0ab417c82a8bbe9b0742346c1905d212a07f42c990531c02352a84fca391a9641bc84e90892105427665085231d362fe45f450259cea38048125095949a293c5298c9f20be2bc46768e771b3635ec59c8f391cea340c84dcc9716662cc40c28e090176360463a8e32a0b3265454a8a3920b23d926c1ce0f1a8e417464b8c9f16662bc45778b311d02365c63a8e32a12332842918e9b17f23562844cb3316624222846cbbf1fb2352c8468bcf2122360c70786570776356c7d8905d211a2efc7ec8d4b179e42446c1909b211a2efc7ec8d4b179e42440d18e112129426e805909b1b06383c32b83bb177e325c64f905f13be2cdc59a90511af6384459c8bbb04fa3cfc07d85bf1bd5426e6cd8e7703fa164c7004d83977e3f646a58bcf20be277c5a58d831a8e33dc7008be31b1e41947f58593077632ec13e81a303fa2b1c79f8e77197e366c6bd901901f642665ca8d58a12f02546d95095977e3f647008d4aa12342445df8fd91a962d2c80490051bb241bc4ca905f1a02417479c909520be2efc5a58fd91a9640248028dd920de26544ef908d0bbe3cfc6108a971ec9425680590370b7e3352849cce30df1424682f89df211a2efc82e8c97193e2ccc5788aef1662351c8348f3f025a3a046cb8e32979f3ef4818902b1b362f3a847ce771b36195c1dd8d5b192e0e5c7d88d7b16722cec73790170af9422684480baa11703ec6f5508da0be277c79e8bbf1fb242348458e0f0cae0eec6ad902120ba325c64f8e771b363ec46bd8c7516722f3417e8ce3030a3822846c1fd0b2638046a5508ba0ba325c64f8af115de351c7408d9718ea2f32844cd8118ea38ca841cb3516622e92704cb3516622e9282ed05d1c12420c6e49083149a417c79c8e749b932d2c80490051b9237648108a9520461bfc8378d4b20a5421e67b8b4b201240146ec8d4b20de26545d090859696305c6118d55204f21ac59189a520e5420e5df8fd91a96420c704905d1b92417c4ef8f3d204239dc6cd8c9f20fe382482e8dc920be2d2c80490051bb22efc7ec8d4b20de277c79e90211a02327c707907d2032409c79c508383fa164c70050818f821b7c10e507f8cae0eec6ad8c75152a417c4ef8f3d169640248028dd9177e3f646a5906f132a1bfc6808fb11e7235ec8088b7316ee3cfc6308b23169640248028dd920e621ac7b28c23209940ae6c18d471af5409e54a902b204d41f66a38c7516662bc45778b311d02365c45b8e32a0bf2eb46fe507798ea352c83788430dfe327c83c8a37201a41dc66a507998ea210c37f8c9f20f241cc6538a991bda2a1456c4e0996964024802905d1b9237648298d4b20de210c37f8c9f177e41447088e09175a37f44ef905f175a37f45a59009200a41746e48dd91a9641bc37f8a4d1e7239d48108a992045417e6808f3d1e72408452a905f2092317483a821d146e403466a8b2518ea41da83dcbbf15e22bac4858f392092295452b900f8f82403a83cca3315e22bac52a81ff1ce5) (ReplayFast.packedGroup 6 0x415453a8d4b20323fac5d0906d1ec6303460581091d3632ec5428eb1176d350e7078cf7172e2d2c8188d4717ba41d46a18bf120c240fc65f90672031350e8298d4b1c1e33dc5cb899517ba41d482a8a7520323fac81f8c0b17413f0e6e88e031f852a064ca903f1826302c7b28f6715022b947fccff91a8529d682f8bbf04fa412283dc5e1176d2f765df8fd91a962f7483d8a7520a242645df8fd91a962d2c8049005179e3764837905f1a0241d479c86570776356c7d88c5b165a360c69d900b125a2cd45988e771b3635ec59c8cdd201240145a58bbf1fb2352c5e7907b0cae0eec6ad8fb11b3635ec5bb8b7321323764837905f1a023ce46c18d3b201624b42df901699bb33545818cdd192e1a445368e0299bb2e9413b8cd71a4619c48464bdd83fa164c7004b7b8b7e405a846cdb30a563d4a80bcd251746182c324903294db0ad46924a75a0f62efc7ec8d4b1b0634ec8058d0121322d2c8049005179e3764837892d132a417c79c903719e2335453a85bf1a4934ee83a81a320a22a5c83d8657077641d484c8bbf1fb2352c5a59009200a2f3c6ec906f045241540d1905120be340479c8995184234ec0f68a6d19f62fd463a8d4b166e2cc47008bd50b26098462a8b2703fa3d4c73b86d51ab23344537c3b30a46353a80ac2e1150d36ae7a18ecc9ba3195c1dd8bd11ba2380c6d5507ba0ea417c4ef8bbf1c1e40c467b8b97132a41ec80a8d011e7e29bc2df8e0f19ee2e5c4ca90752032405c6108a971ec929be66a8a6f20be405c6db8f3894df406483a8b03192e33dc5cb892d0452351c84c905f16962bc45778b3516623a0479c8f07174a227c6508a8b16ca32fc7588b93181a29ba80ad07b20be277c5df90151fb2340479f8d4b1c02164c0fe8e7720ea2c0c66a8e0f19ee2e5c49689951a8e2f8c1dd8b4b2132417c5998af115de2cd45988e811d0a3ce47838de51b6e405c80c908d1c0602543488e6b113e20bc5b28b7aa1072a346108f64a11b0ad469250159c1e33dc5cb892d20622d2c6c790752132417c5df90150346340480c908d1e71405683d8e0f19ee2e5c4ca905f13be2efc7ec8f3f1a963fac6109014a0f7383c67b8b97125a26546a38be3077640c45a58d8f20ea426482f8bbf15e22bbc2ef827d025a414c80c8d011d02352c79c8e131c023fac2c981fd206e39dc66a8b03164e423464b853f1b660254701508d9a4a2e8c305908ca0eb41d45288a4d149e417c5df8f391cea408483d908319aa417c83a8a4d1e7239d48108a8f177e331c6d18d4b169640248028bcf1bb241bc37f902317ba3374485908f03fa164c7004cdda106335482f9075149a3ce473a9021151e2efc6638da31a962d2c8049005179e376483786ff20462f745788aef19ba420c66a905f20ea293479c8e7520422a3c5df8cc71b46352c5a59009200a2f3c6ec906f0dfe408c64b8a5317ba16d484f8a531b3635ec84d8bbaa13f39dc5dd8d7b213d33766c9908f0a862eec760507ba01e41226e4cdf719f141d6832902120be2efc6808f3914aa295c83a8bbf1fb2352c5ee8d8320be340479c8dc92106419481090991216402c82e908f03fa164c7005075a01e412282ecd4b20ba33546a58b4b201240145e78dd920de1bfc52a8a57201a28dc10e8c5d125a195c83a89b51e6a110c692505d9b3639dc0fe85931c013726828905f177e3f646808f39210633546a58b4b201240145e78dd920de265481b4c9597f21d2c74d5083a10629445268a4f17ba417c5df8cc71e72368c73a8d4b2042360c64a9083149a2efc6638da320be3ce473a902114a2293c5ee8dc920ba352c6c188e9201616d484d81fd0b26380282ed00f209132568288c9511d2402c485900f209132565268bbf198e368c6a58b4b201240145e78dd920de1bfc82f8f391cea2a64811509b94a639dc6cd8d7b1672426a834c4891b61420e5ee90652042420c08788e9192e195c1dd8d5b20be277c5df8b3315e22bbc59890691b06402c6808fb11e72295452b8c75201e3cfc2da8e33083e1f2c66f8c951cee2eec58850699a96346a64ac65707762ccc59a8d9b1c0635ec59d8e690d1a3252841d0831cee07f42c98e01177e352c7ec508397ba4194810908320d228ec84c905f201240145df8b4b1b3640ac82e8fbd1a96376483786ff125a340479c8a991bda29cc6925069a0d2419482f8bbf2056402c83d8d00a0d3366c73b81fd0b262efc7008d4b1fb1420e5ee906520424144841906920be40248028bbf169640ac7de8dd920ba352c83789951a023ce481b8cdca0d3366c73b81fd0b26346c7008d4aa1072f7480490051696420c6a58bcf1bb241bc37f8d83201641a45ee906520422a5482f8bbf20fe340482490111e7141a66cd8e7703fa164c70050839fb22efa82ecfd9177d41467089050a0ff16d483f4d83a056360c7005065a0be277c79e4bdd97ba419482e9083204228e464b8a4d1c1e351c5f183bb19ee2e5c5df8cc715e22bbc6d18e811dce352c78381f11c02164c0fe8e771c1232848488e9b19f241a45fc88a71ab1420e526905f1e7239d25eed05d20ca2f740c2902097bb293482f8f391ce9389e5f8903ea0bb419482e9065149a417c8108f391ce941765268e0f19ee2e5c37f905f1e7239d454c9022a0273d646649002a0cb419480c909920be277c5df8d011e7a)) (q (ReplayFast.packedGroup 6 0x372c6ac4deb9c1e33dc5cb89951ec5415679c8e7497d3192455e8b949a87383c67b8b97132a2d2c81890191a8642345f48d5520aa3fac6a5905297d32fa46c74b9598563ac26a1cd432032383c6a38be3077633dc5cb8b951bd6335464a90952122383c67b8b9720622d2c3738d551a7632fc6388db8a123356473b81fd0b2638046a59052a12b37ac66a8e0f1a8633dc5cb86ff212a383c67b8b971a8637ac66a8c9514822e5480c8d4717c60eec8188b4b212235643738d55204e34ec65f8b65213534ee55b85e114eb30ac7584deb972a383c80c8cf7172e26545a5903121322f445df8deb16060c245938a751a7642646f5901906122c0c5938a751c1e2a4467b8b97132a2d2c8188d8f20a6352c7f5907b20fd34ee73b81fd0b2635147008d3b20aa352c6aa8f4305f23b326f5cb951a8640646f58e0f203241ac71f8cf7169640c459a8b311b3a383c80c906b1c7e351c5f183bb19ee2e5c59a8b31156a409c13b8ba51942148c6ac8c331d61367665f8447174a409c13b4deb9cee07f42c98e011a963d0c3e28deaa0f7383c55a8b951a86406467b8b97132a351c5f183bb169640c482a8d551eca1b9c6068d5905023ac2835cb951c1e350c80c8d4717c60eec5a5903119ee363c5cb9099177e2cd45988c9520d641ec6ce8b2d173e355462f86e705f236946ac800d1cee3c1c0fe8ce90b2632fc70090611a9636aa5cacb95203242841848b031c1e351c84c8af115de2c9c53a90531d02352c7098feb17960c747d34b9599aa2e5473b81fd0b2638046a59052a0f7290454889951eca3d8c60581091d3641ec65d50a19c1e350c67b8b970dfe42848518c571c1e350c52690191a8e2f8c1dd8cf7172e426482f8e3f2126424451c90211e7239d2851ce7703fa164c7008d4b20a5428666a8b95212b39dc0fe8593204a408e8108a99030a408a5cace0f19ee2e5c6a18c95148240646a38be307762bc459b8aef166242446ac8d4f162211ba849cb351662424c5d24e3f916e406262bce0f1a86406467b8b970dfe315c812859303fa39dc45b8e3ea0d7383c67b8b971a86325480c86ff1a8e2f8c1dd8bbf20d60ecc80c506b9ab239dc0fe8593204a38047ab8d4b03be1f147a18ef11d9937ae5288a4f177e39d4766900f2041418e54690629c7f33dc5cb8c951482351c5f183bb21322cdc59890911c7e35625f4c2c1049a412a83fcbb71ec6042465d509b98e23dfa6ced0191c1e351c5f183bb17a235140fe8e770766356271fce3f1b3a353a62bd021030a3d5a64aca4119293d5e8108a8f204640826a1d0192062383c5a58cf7177e350c7ec8d4b1eae42347f58b030612315a7abc3091606383c5df8fd91a96351c84c8b4b15e22bbc59a8b31164e315c7f5902704ee33a474884cf1eae3b043634c57977e3f646a58e0f19ee2e5c4ca909920be277c69d8a971eca3cfc60b8c1b17aa1fc466ec2611bc529d67078d4715e22bbc7408e851c26336c73284531ead2e7e55b8e0f19ee2e5c4218b49168a2a446ed8d35112230b47c18ad91a1a20b41dc8eb1173d41f6448901a9f4f383c67b8b97132a417c5df8d3b206e3e9a84fc7c5063a333a6a1d0191c1e33dc5cb8995169640c482f89df177e350c84f90191a86383c67b8b97132a2d2c8188d8f20be277c83e8f3d14ea34ec66e8fea94eb40847078cf7172e210c4ca9099156e34ec54c81851fd631d453a507da032417c4ef8bbf1e7e383c3e2907ca13f335479e9021213e42347f58d3b1e7e2a3c707903119ee2e5c4ca8b4b20c6355417c8c56a13f417c4ef8bbf1c1e351c67b8b97132a2d2c84c8af115de2cd4598909f19aa2a3c7078d4721322bc457787c518ae3fac62e8b251b4a3b04363509f9e7e22dc69d8feb164a409c13b8ba5088e3a442678f571d821b1a846ccdd1b1d409e7078d4715e22bbc5884c579c1e33dc5cb899520622d2c8318c57204e355251ecb251b4933761f484c5209529d662d8b291b4a00346e18f4f194e2b62840ca5514ae420269dca971a75415654b90629a87352c7ec8bbea127424c71f4bdd98b6369283ac1fd1a8941ce3e29072a13340248028b4b213241d45ee8a4f14a2350c8298d4b179e37646c1906f045241548288b2d034629d48058bf1207e316c66e8e0b18ea087451e8e9b194233548218b03093e09dc66b8d23211940f6700859303fa39dc6cd8d7b16e62ddc8194cdd97ba414c6a58b4b201240145e78dd920de294c6a18d8320ea415482881a3201630345368a75183a42645f88c5b207e2cb4496865707762cd45988e0117aa164c13081fd1cee366c6bd8b3916e62ddc65b8cbb20ce2e9413b8d2318ea3d4a833cc970d2234943c18e02a0ab40248028b4b20a6352c5e78dd920de265454b905518423d9282acd4320a6352c6c1907520be2efc82a900b209241d40968bdd20a6352c5a59009200a2f3c6ec906f132a2e848338b2718362bc45778b3516622f541308ba70daa338c7608b3919ba40f2536c0c1156a3ac266ecc971749419e5ee90531a962d2c8049005179e37648378995207e302c5d04cd999b236ca6a1d07515e22bbc7078d4719ee2e5c4ca8d4319aa2a4459390671a7633747f58e811c26370c5818c751f4a14ac80bc49f1b6533766a590529a7730847b250679c1e350c66a8a9119ee2e5c4ca8b4b2062363c5ee907520a6) (q (ReplayFast.packedGroup 6 0x360c837900b132a42248108a391eca3d8c82c8c09021204647538adb207942265a59009200a37646a5906f132a38fc8288cd5151a42645df8b030612420c7b28ecd182e306c3f890891bc533965a59009200a33946ec50258fe2381a83fcd73150a37b2672cbbf1fb2352c83789951a0238fc6728cd49d372ce459d8e6c9f171edc3768df49c7f38fc5e78d4b20a53dae37a89bd1dea3dac7024e3f969640248028dd91c7e41bc6a590529c7f38fc5a59009200a37648288995156e2a5c82981df10c23e2c7b58e9a9f17352c5df8d0117c6414454b89950cae0eec6ad905f1f623ce47b28f63181a1174758903c9ed7302c7b24ce5a0a2417c81b8f389c7f2d2c80490051bb238fc5a59009200a37646728843132a2f8c8288a97156e195c1dd8d5b20be277c5df8fb11ec63d946b98ad9181a305c6108ae3194e412481e8b231d62178403e8f3d1ed63e2c8104ce59a96414a71fd06f1a96414a68ac5e1148230346058d151d3d41f66108f5e976f1d2c5fc8e049c672ccc5988e32986733347a9509d967235ec84e506b856a1bb40568df49a0f0ecc6834f8b8fe2127c8164f6b952e309c37f8995108637b47b28f631ae628cc6048c1b14e22b8c2e68ea71ed63e2c4734d4396662cc445b8e338f8a38ca5f1d0991696383c8188d4719ee2f8c1dd8d4320d630cc8258d55176e335483e8c970d2a18ac71f902119ca380c73b81fd0b2638046a590529c7f417c4ef8e751e7a293479c4e6b985629b281cc2571ac141f65a48b4520fa2acc6ed8d34a0fb2a447078cf7172e210c5a48b4520fa2b625dbce0f19ee2d2c818906b1866412c6aa8d43172e210c4968d8f16922d1455b85bf17d22edc65d8ddb1a6a22446168fc11a261e3c5708e30a097363c30d85af209537ae5df8e7520463402619cd431c1e351c5f183bb213230cc6f5903903fa39dc7358deb19aa38fc7f58d4b20a537ae6a185bf1bd63fac6a590529867350c7078cf7172e26548188b4b20be277c6198cd520fe1a548108f3d204a3844841906317423b3c6aa864d210941fe619907f19a930ce61981fd1a86383c67b8b9720be277c6cf88e90fee408473a8f3d210e40926cfd0531a9637ac7f54e6b992e18ac6728e02a0d7350c8358cd50b7e39aa843cf431de238448438ece9cd741ac66a8d431c1e33dc5cb892d1a8e2f8c1dd90311696363c59a8b311cd62c0c6cf8d5517d22edc65f8cbb16ca414c6a58e01204e164c13b846f03fa39dc5ca8ba320ce32843df4d9f9cd6367c5968e0f1a8e42645788aef18be369476086c69b3f41ac66a8d431c1e33dc5cb892d132a351c5f183bb169640c46c78d9f1aaa2fa45db8cbf19762f446a58e011fd6164c6118a8103fa3d9c84a8ae51a492f467079031169633dc6c78d431b3e35548358cd5172e2f445df8fd91b962a0483a4d9fa0d633546a18e0f1a8e2f8c1dd8b4b206233dc5cb8bd1177e37ac6a28feb03fa352c73b8f431fb240fc4bb8c951de2304c6ac8ecd14da31b46cf8cbf02362d943078d709cd741ac66a8d431c1e33dc5cb892d0dfe351c5f183bb20622d2c7358d4b1c02409c2c9846f03fa39dc7bf8e0f19ee2e5c37f906b19aa39ac6a58e010b2607f473b90991bd63fe4592902708de350c6a38be30776417c4ef8c5f1b4a00346e18db9156e383c67b8b9710862a6456c8c75194e3d3a6dcd0211e7a25dc64a8ef11b713dfe6aa8be9172a32fc5d18b65194212247bf4e6b977e3d0c7ec8e7520453fe67078cf7172e1bfc5df8e111fd640946a590231fb137ae55b8e0f2062350c5a58cf71b1e2e5c4218995152e37ac7b28d73181a2b8c7fc4f7f9efe31c46ac506d9e7a40826e5ce0f19ee2d2c8188b971a8641ac66a8be9197e39dc6a38be307762efc7a18fd9207e32545f88d591b963b32540c92d12ee2a04718506b9a86383c6a38be3077642646c8906b192e41b4672862b1c0639dc0fe903899cb2c0c5938e0f1a8e2d2c5998b35012a33947328b650d9a335c7488cdf105e39aa836d06b1a86417c4ef8695204239d479e8a4d1e7130ce6a18e0f19ee2e5c4ca8b4b2062363c5e88bbf0b2635147008d4b186641b47ec4c339c1e33dc5cb8bd1177e164c6a28e01204a352c81090591fb141ae7078cf7172e210c5a5903116922d14548906b1b2230cc69d902704ee383c6a18cf7172e24b462f8d9d193e2e8c65090429b3b107c5488e0f206233dc5cb88431b3a2edc55a8ad9194e3f6a835d06b1aa934ee71f8feb1a96414a619ce0f152240c45a58cf7172e210c5a48b451866426469d8e0f1c7e38445928d4715e22bbc62f8da51d821b1a619d06b1aa92e5673b8b9716962cdc64f88671ab2354c650860f197e2ad45ca4d9d800e383c67b8b9710862d2c8188d8f1a8e32ec74883b918d2344c6538dac9c7f2a447078cf7172e210c5a590311b1e37ac084818f1976332c5db506b9bb634d4559889115b140e62c98e011a96414a6dccdb91d9d34ee7078cf7172e1bfc5df90251c023d5c6a58fd8a0ff350c7078cf7172e265437f8b4b2062363c83f8f57204a38445468deb20da34ec0848c0d181632ec74d9039176d41fe7078cf7172e265482f8bbf1fb234046a58feb206e3ce283dc56b1ac5426e6348f889b73367c6ac4d3b9c1e33dc5cb8995151a3d92848c6491d61425673b905f13be2efc04288671e7e) (ReplayFast.packedGroup 6 0x19b482f4c99964a317412b866d1ac232646584f8798063e1a679cb6716da3a22719c11f04ba286a7dccfb9213140666829098a043331c7dc8f409b072c8c818c8cd0b862e9a832c8cd174d2cd66828b54969726947d24e73937e39ca7cccc1b1f31417e1968b98971f28742d38f3116822e3a756cabf158a3ab284ccf411779409663090249f933f246844bd79f922f5a7dacd051f693eae7d589df14a63cfa7f4cfe92132408c640905f177e2d2c59a8b3120ca408c640905f177e2d2c5788aef1c1e40c46a38cf720a641247428d4b19b6360c8188e0f19ee408c640905f13be2d2c5268f3d204211343c590189b073ce473a8d0120421c641ef9018a0cb419481090532092352c6c18e331a962d2c6c1902319022cd4598844d0f1641448058b2518ba33ca719cf391a021c641ef900b20a22c9462e8cf3916e1f146798e33083e0bf46cb8e1519c62fac5d28b391d1d38ce63a8e32a01340245a48b45203d40667f59019211a2c946b55099a1323fa6811905f177e3fa4811905f13be2934292906c9fd33ce473a8d010c26408284cd02320be2efc663909920ca40847f490652042408c82f9009200a2efc6638b4b1a864194810902320be40248028bbf1696113482890532092352c62e8bcf1bb241bc55b8a99030a210c63a88b7165240b46538ad89a873ce46d18ecd1a962f3c6ec906f156e2a640c288431a020f7c8288c5d116e31d4594902d194e2b627f4cfe920461e2c805902b1b3639dc0fe85931c02352c8294fe99e72368c6a58d8320161c646805099a046417c5df90991fd2383c6a3905f177e2bc45778c7520922c4420f8d429fd340643c587191e72340284cd05f13be408473a8f39149a3cf2844cabb1f05408e8118bcf1a96414a5f1c7f11e9d3efe55d8fbea047408c5f19089093e408a844cb0321122cb484c8af115de316c3388bcb1c263fa40068b0319aa4224596909916962cd45988beb1ac2114c7478e651672361a5f1cbe3199e414c6a58d831f8616fc8054d519aa234ba7e1cbe3199e21ec7e18c972112408c59690990ce22f340068e1318252f365f18ccf1696414c6a59009200a42248118b2d18b6325c338902d10d6426443d8fc3179a37648378da51ac22fac262904d166e02547098e62979b0c743e28bcd083e335c609c0951cc5333e5a59009200a3764667906f1a96414a5f6c64918563b5a7aeccb315ba344a667d05f177e333c8118be3169640248028dd91eba2efc82f86570776356c7d890531a962c0c5f6892d21122cb484c8977207e304c7788ba317fa3f0c8248c9f012a317418e8dd717ce3992667cd011e72408c5f18b4b201240146ec8f5d0cae0eec6ad8fb120a6352c5818bed125a4224596909918ea333c64f8ba31a4a1924305903c97db127c8114c13956e24b44bb903f1c62304c3c18eb1207939466148ea6a073314c81c4f5d97c6414c6a58d83201642248118b2d21322c0c1848f5d001a384c63a8bca9ebb2d2c804900520460c245819089165a376484c8f5d0cf60fa4262904d1ca242245969099063a2f2c0098d811c6539467289089165a42647098c751795394659b8c5b1ac13d768449023165a426462d8da4966f1a5c2be80870ba62efc82f9049184a414c6a58363045242245f1865716662bc45a48b3715de2bac12b8e8117aa3de47ae8b3916762eec7288dfb1cee327c6cd8f3513ee2fb467d4f578fe2388c2958e60a047408c7ab8be320ca40846529053211e352c0fe85931c013e2e76d8a8f0dda3e2c66587831c393d5e8118b4b201240146ec908917c6417c4ef8bbf20ca40847ab8b4b201240146ec901120462d2c80490051bb2417c37f8deb2112414c832902114762c9449686ff18b62a646f68a7320ee34926f5cf391bd540468378d4b20a53d5e66a8a8f164a414c7ab8d4b147228dc8378d010dfe3ce48088f3f18b641e482e4fc38cae0eec7e14f57a0ca408482f8bbf20a6352c83786ff1eae40347e94dd1877235ca811cbe32046402c6c18d4b20a5408e5a59009200a37648118be320ca40846e88c970cae0eec6ad905f177e2cd4598908120ca40840c28dd0a10333547d882cd2102293c5268a51213a3ce45d280bb1b0231d48078d431d9942068448b2520be277c5df8d011e72420463a8f3f18ba350c20f8d231c2a2e9c1c28df6a04741bc6a590529a370fa42628e2e9ba32f8c6e88cd51a3642246e88b2519aa2d2c80490051bb2408c8329021151e422482f8bbf0dfe210c7ab8d011e7240345428c75116e2b6462d9046a04741bc6a590529a37402c67b8d83172e352c37f8f571a35411e653902c9ba32f8c832902121122efc6638a3b1ba22d2c80490051bb2411c83290212112417c4ef8bbf0dfe210c54c8ab71bd6408c56c8f3918ea329c8088f3f164a41ca823d06f1a96414a6e8d00b1a8e33dc6c18b971a961bfc4218da3164a316c54c8ab71bda2b6463a8477194e3744269902ca0e7316c8395065a0be39d482390649a0f341c6ac50559812301c7534f57a0be293482a8f56a11342245e78d4b20a542268448d4b20a542268448ce514a62d2c80490051bb22f8c8288e3f19aa2a3483789951eca3d8c6068c0b021240ec81e50639812042408c8dbf15b63872844cce5149a294c5a59009200a37645f190511c7e33545468c2720be414c79c8d4b1cea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x399681583091cca0c243cf8b271606068c11f85c31b7636cc6238c550d9a28040098d491dc2338c6738f551a3a421c4a68b51162a3ecc5a787be9ccb39940ea8cd71e22127474d8e3d122235c4581906e9ae332ac2b45015972a366c73b8b34999b41946668d1c9d4338745fb8a9b147e2ffc4bb8ea11e562adc54885bf202a35ca57bc64d1b4232d47458af70ba233d25f3cce115a22f9c6bd4b95972a39dc6cd86570776356c6b28593211e2b947d88d7b16f2366c79d879f164e2c0c2cf849f1b6628040098ce70b8634740c980231f653cee32b83bb1ab63ec46bd8b0d161e3cce7e48bc89caf36cc540c01319ae339c68e8193150138366ec81931c19425664f89cf212a1ec479a4b959ba63ee2843c79f164e2c0c61e823f0b8609242618d491d861b344698db29dab2a1c7b24f7f956e16fc6b94ff98f3e36ca832c79f1cc52b96572906515ca294432b83bb1ab635942c9908f17ae3fe42c98e01211e352c5288bd70f823f3a832cb351cee41dc6cd4ff998c238b26a8cd5108dd2f1e08f8bc695cb2b9473b8d9b20ee195c1dd8d5b1f6228445728e771b36195c1dd8d5b1aca164c8478bd71c3a28fc5ff8d051af62c345878b3916762cf459f8b79177a3f247008bc91a96368c7fc86471446288463090651b223872832c5c31646419483386d506c2348c44580870afa337c20f8df31efe31fc2c98d7b1c02352c587908f161a3f245e48b3d1676341432b86870dea26f402b8f8f1daa3c8c8438b3d16762ce432b818520ea40ac3c58b94a10f35146138c99152a3be42948949210e2e546068c231cad3dfe7bf8b791b3633845f38e791e663cec5878b0d1f922f245b98b3b1672137432b83bb030a41d4815878b091235c47788c9f136a193479a8d3d08b23b546d88d2d185e3cda7bfcd4519322a546b88f771efe380a7fcc5931c02352c8478a1117ae1f047e74f7f823e09747344d7189a6380c54c8f76a0eb22dc71dc7c5121638f25cacefd012212245ca8d3d1e6a267c71d4d3d888623d469e4dcb8f8a38f26f9ce771be63562572cdd31f71425620f8cf51bce2a060118e8a97a323a46f650679b8637a457a80231e152e5677e8091193e3702813cb230b864194691841f06c21b542698e33004a3bc2843c6f51dea38626cfcb231ea52a1e0a183071f1e2a1a842c6d5213a3a4a7afc44d1ebd33ce6e990209d27339c6e18cf31d25392e7228e4b0b6634a2767cdd320413dde08784771bd92e3e62e8bea979f11348064e1d9c3a31845e78e771b362e3c32b83bb1ab635942c9908f20ee28447bb8bd7161e2c347e48bc90f3e2c9c2e18c32a0771e2c38c8fd29c2f2a3c71788430d2a2b646898ab515660ee470b4f77979e39dc6cd86570776356c5c79077143e31d46b28593211e38046a58e1d1a0a33547168bbd1b46049c7bb86ff132a40ec5918b0f161a3f245e485c3174e370c3ff8ce713f2348c4bc841f19aa2a3c5bb8b731436325c45b8149118637b46408e3f1b4940ee6a28c99206d3dde5c78bcf1cee366c32b83bb1ab635942c98e0120ee2c8c63a8e1d161e2c348478fc91792170c5d38d23083e1b546a58e2d177a368c50f8a1116f2341466a8f771b3622dc81d878b205540ee6cd8cd5024e2a3c32b83bb192e22dc2698ded2056380c34386ed056a3b6476d8bb91be93dde7788a1b193e1f144da8d4520563cd464c887508861a546788f771a4938fe452864d10d632d482fcaf71c6d3dde77f809094372c8c5878b0d1f922f242e18ba719ce27e46918979083e0d8477286d519c62de45bb8b3f167233545d28ef10c06237c08087c5136a19347638a1b16ee2dcc2298f591956229250dca1b0cda00947bb8d610f263ba2621c24305723f9a64cc44d07be3f9a5f3cb7716e634fe5648acd1a7e2f9a662cb25198a34dc68b8d19207232644fc8c431a56417a5f3ce79154a38346c28be699cb1e2c38c8fe6971f2f3c73b8d9b0cae0eec6ad8deb1af538765e78e771b3641dc32b83bb1ab638746b28b8ea0ff2a3c64b84d31c061edc376907ea0e7345c68c8f7d9dbe2c6c7be504781ea01e47e9500f9e722514680509d96ca3b0a5c7c5931a9a3f3a815cb7716e638bc50ecce1143a2de48158d851bb22a945c7508187263d8282ecd291c8541e62e18f52a0ef195c1dd8d5b1bd635ec5868b0f17be3f248478d650b253f267e48a191a1137ae7cd8d4b1c0235942c94e1d979e39dc6cd86570776356c5088d650b2631d43e0908f17ae2c9c581849f1c3a35ec5868b0f16722cfc5bc8fc917921e7c2e18db31402004c6718ce7202336045d28d1d11be3bc270ec5931c02352c7f7508f998e423c5268e011a96368a837cb2720dd423e7008d4b1f3940f62e18cce97cf2d046a04ef1896e34846f38fb2966f327c6688ebb1cee366c1dd8f351a5220246ac85231aa534166828cc49b7708fc3cf8b03164e33bc6dd8ce7002621fc6d983091ccd372643f89f91b91359e3158d669827064c7634dc99b923582619cb03093e19c46198db2999f316c6674bcd93aa2bd46918f44999f333c7d24fc39ea6333e1768f4c9b0f127c62d86711bc53df665c8b9901523df27f1c3b31fc541be11f8c5b1b752f3e59a8dd31f71350e58183090bbe2f2a836cb0304fa407c7098c5d001a358280fc49f17952cd65268dd31669300e6468ba4a0bf) (ReplayFast.packedGroup 6 0x1f0c593879f152232dc6d98cbb0d9a374466f862b1be62e2a7d9cb0f161a3afc36a8fb299b3351c5ca8f350b4e33648028dbb16f2351c5ca8ea11e6a327c6ec8ce106c6210c2d38b7716e62cfc59c8b0f161a311c2b58f34988f41346238f05017628645d28b630b7e2fa469a8cb711223d7465d4cd987663cba623cb0319c22cfc59c89bf188e3f041b98cd8988f351c70f8b949b77054c79a5095975a14fc64f8ce1125a2ddc5b98be9196e32ec3c18d251b12411c2449049114e34ca6f4c37317f6122461a8db09c8731847a7506997f6003c617886720d141060e89041137e3c1405d4f359a8e2e546f88f311e6a2c3c58685d11c86351c5ca8df11e62127c79a85d10b3e0b9467a841f1a4637a2721cebf0daa3ece5958c63162719c47a75041967e2ce464689fd174937a66318de89e6b40145bb8b7316f2351c5ca8ea11bb2413479a8ce1167e2ce45878b0d208240145bb8b7316f2351c5ca8ea11bb2413470f89bf1606338459f8b391f8232341b9849f19b141065e48f051f9202ec69f8d4b1c02164c6b28d331c3e3f0464689fd208141961dc8d0c99b3167c593879f19b22e9267dc9f719f52ebe5d78b531b593bb659d8b39061238f2662c1652105334e2e18d1c94332cfc59c8b030f7d3cd679a8d47172a37c479880d71432167c17282ad19a53cd624f8b951a8e169c6f88ce116f22ddc5b98b3d16722c3c5868f350b3e2e546a385a71be22de45bb8b73198a323449b8d35164e1e7c7ef8f3105ca272450e8cf5083e0bf40658eed19ae3bcc6688f0f20ca36cc5898fb3167a2ce46368e43189230e46d68e491cce1d6c5ac4fb39f82413279acebf186e39f417e850d1116353c64689371a6a2d347ef8a1d1e6a41346368e43189239245ae8c7519e93a865528e1e9e6b3f046704d3fa09e331a670cce1200a2de45bb8b731c5e34fc6ec4b5996b216aa7e0cab3185a3f0250ecb7716e6329c2e8904d185a2acc7c14cc5972a37c46a38cd305ca3cc2838c87b20e1286659e8b39161e2c3461b888b055a353a669cb3d1672334c6a74f9f98be19ec6d24ff5964a3fd25ebcbb517ad3ed65f08cf70b4d2ec652690989b0b3cbc5a38dda966b2cd46e98fb89a83330c6858bc91f92374c8105009954a40246828b94968b33846f88b95168a3502802cce1200a2e546c28df09b372eb47e54dfd93be2eb65d68dfc99c333846cd8e7717623e7c7da4f4b942e284c4df8a191e9535465da8bd71aa22ed43e08bd69aa31b7c7e34ae59986342c5724bb79e5a0dea706c385199d422e17284b7199e064c8454fdf954a3f7a7d4ca511f523e7280accff1aca3512813ce37118633d2682cdf91e5e3df65a08ddaa0fb2a3483e8f9919123df468b4dcb96762ce46e54fd38572090c7e9505b957a416a732cc63209935ee54b8f64a01f21748074f7d98aa3df41b08fc29fdb306c7f64dc78f8a31fc4d28dc696972ca462e8b4b134a3cee6e187ff1a5d2e5632b83bb1ab62e545bb8f3b1af635942c98e011a963fba840cc1b21012e3e5928b8e9b3340e46298d989e77366c73b8b351ba63ee2609cc3d0daa348c761841f16c6304c68f4e1d98de3d22694cd291c8d33ce6168f84a0ef365c7784b95972a41dc6cd8e771986342c5ef8cf31f91423e55d8ea6a0572a347cc506d965a41b25cac6570776356c6b28b952056164c8478a111c3a2f5c79d879f164e2c0c38a849f1b66004c67385c31c45387670e8e650cae0eec6ad8d650b262e546828dd32056423c79d90270b8623345918ba706c2337c59f8b3b18c239dc51f86ff1c5a40546f98e03021e11dc70686570776356c6b28593172a423c79d902b1c3a39946828dd3176e409c6308b39119a2cf46a88e2d202a38042e18b23174e370c3ff8ce713f2348c4bc849d083e1b546a58b7916e62cec1b18c990f16351466290751b4a287471f8ef115ee327c4da904d1e6a30bc60f8ea09c1b2a646f64e3f919a0f840a48e3e9be7047c12e84d31cd1409e32b83bb1ab63ec46bd4bb7976e2c8c6308593211e3cec46685c31ea61b546688b79167a2ce46408e77147e1bfc32b83bb204e37cc7018c95202a2a647bb4bb78cae0eec6ad8fb11af540ae32b83bb1ab635945ca902b1606164c8478f3b165608fc7d88d7b16f21e7c2e18e57893e395a815ca110b26423c5eb8e011a961f047e74ea18e862f0a666d04d18463d925f3c9d511fa3b1a80acbbd1a9a368a6a8ce771ab235446f94e79a01a37b46d18d8d177941c655b8a9120e1390e2b58c6d1c852e566cd8e77166a374c7dc4e659cca195c1dd8d5b1aca164c5ca8e79202a2f9c6cd8e77166939e659a8e771b36423c79d4e65a0ee366c73b8cc31a1633cc572cfc917bd405680a8ae5164e1e7c63085c3186540565ca8a530cae0eec6ad8d650b262b9470e9015211e35ec59a8e0116722cec59f8b7316f2352c7e78e6514a62ec46bd823f16f239e45b98e2f164e333459386570776356c70e8a53176235ec6b28593047e2de473c8b731c5e39dc59e8b391a0a423c51f8c811d4240ac0d183591a8a420c24d85c3176e356470683b31a3a1b546918cd1083e353c6f389371f65333666680791d41333681585c301ae38346664e6596062c9c3cf8e650cae1e7c5938b0314a635ec5bc8bf71c3a28fc03c89771c0a11642cf849f1b66335c2df90951745)) (q (ReplayFast.packedGroup 6 0x33645c48d47172a36ec670829f1aca2cf46998d23083e2c3c6cd8b0d1426340c5e48df10b4e41a479787c5210e0b94798508798ea36ec71b83e119e92cf636a8cd1167a2ce445382ad1a9d33066398cc09b7740145878d9b161a33647348b891426340c5e485c31646351c66a8bd71a7e352c6b28b79172a3a846ec8ce11086169c5bb8b73167e2cec5488dbb200a32ac5878d9b161a33647348b891426340c5e484b71646351c5eb8d6516f22e547508dd90b4e2ddc5b98b3f167232048438bad19022c3c6cd8b0d19b22e245098d03179212dc5918bd71a7e352c5bc8b7716e632947e990471fd6412462d903d20ce348c3ff800d05ee107c5ee88a510d6193457b8cb51186417a843cf2f116e421c8268fb31b9615f46c08f071805372e5d68ce106c62cec59c8dcb1c7a41241d98bb31a6536ee6dd8ce1132a305c62d8d7b1fd536ee7e186d506c2348c66f841f1be62e2c3768dbb200a338c5bc8d47172a3a846ec8ce10b4e2ddc5b98b3f167222dc5d28c8d0c0634d47638fc11e6a379a6ddcf2f0c5636ec6b98fb315162acc8268d3518d6180c5e64e69a00a2eb46a38d6516f22e547508dd90b4e2ddc5b98b0f161a39a46a58de51e5e2a6434a902f1e0a329c7d9904d1faa352c59190051a8e2e546f88ea10b4e3cbc5b98b7716f237648178ce110863dfc7988ca914763ecc8268ca71e0a1a546ad892d0dfe297c59f8b3b161e2c3463a8f4f0daa0d846e18d231d7e337c3ff800d05ee26fc17288031422284c3e08e2d1dd211946bb8bc7175a107c5ca8d470b4e3cbc5bc8b7716e6320425d878b1fd63ce45ee8bc11c7e2bda5e3cded18ee2f1c5c58f7710aa015452e8e310c922b4a7eacb231faa2c8c6538b951be2351c5878b0d146e26fc75f8f310daa3fca7eacfd5190240ec25d88d10e321e2c7a58d091fd63ce45e48bc115ea2334833864d1436348c3ff8cb51186107c82f4fd5964633545ca8ce110861bfc6a385a7167e2ce46f684e30f6e31d46b98b8b1e9e2acc26986d51a6a338c3018ba49e0b33844ca8c1718b63fac25d8f649bcb2a645868b0f1bca3c147ea84b719ce38347348d4b16762ce445b8ef120ee39ba778d00516462de46a38b951d423764670899516ee2dcc81e848d199a3faa6f2d00516f2351c5ca8ea11c1a376467085a716ee2dcc59f8b3b167202ec1108de5200a351c1108b79172a3a847068dd916ee2dcc59d8b39030a22dc737848d209a3ecc7788b949bcb22dc7378ba5091a3234301904d1f8234d2770c6d51e9d38368028fd51cd2352c5bc8d47172a3a846ec8ce1132a2ddc5b98e0d13621fe47708fea9c1b40145bc8d47172a3a8454c8dd91be22ddc5b98b0f161a38348028b791a8e2e547508a991faa39a46a58dd919c226545bb8b731bca329c7d9904d18c619ec7f58c271af63e647b18c0917aa042465d8cb7156a40426f2d00516f2351c5ca8ea115323f547348d4b1aca356c66c8dd919c2210c4ca85a716ee2dcc7788c9701322e2c5918de5022600342be82f71b4233841b18b7716e632bc2b48dfb072e3d526d0d04d091a421c33d8e531fd626947b18da1031e34d45598d0c9c1b33540c288b716463bc46538fb3209a3cc4631848d1fe61b546918ebf083e379a808cce1161e2c34591811920063a9c36a8a37137e3afa7eacbad200a39a46a58b791a8e2e547508dd916ee2dcc5878b0d19023f546409005116e351c5bc8b951d4237646708b7716e62cec59c8c751446360471e848d202241327eac9bf17be3afc7e486d50d8e3f547f58b2918b63e7c6fb904d15323ecc77881851c1a3352778cce110862b646dd8ab719a936068028b791a8e2e547508dd919c22ddc5b99077091a4134808cfc11c3d41de5868b0f0afa30dc6cb86f916f234846f38ec69eab327c2639039196635dc3a18bd49bcb2cfc59d8b0f161a37946f98c36a10f2de459d8b39161e2c34631848d1c7a15f48338c369cd32c3c69f8f4b161a34245e48d6516f22cfc59d8b391cd22e546a385a7210e22dc69f8f551f9e32045878f4b161a34245e48b790f8a372c2be90770df139a67348c97030a02645c584b71646170c6f981810e56097c6918ce3202139a68028a99161e34fc7a58b0d1a122f7c51b8bc91a8e35945bc8b951d423764670892d0dfe169c5bb8b73167e2cec73c8ded19aa31dc6c68bbd1b4611dc5c5811f09a639a4395825f1b023bc464f8c4716f63cba843cce51e5d3d5629286131fcd29d655a8a749bf733844ca8b7716e62cec59c8dfb1ea928765878d3f1e962c346848bc905ca2f7c6708a1d0f8233d40b08fce9eab38f47f58c811dc32a546664f5d84ae3d626d0c4d31b4140be8028b791bb233844218a5f16ee2dcc70b8695205e335250cc7a30ba2312a5c4cd9b161e2c344df8b8917bd39e65478a3719c21bfc73c4c4799b234fc5eb87c50f823f3a66ccb0f19b2352c69f8f4b161a34245e4823f16562de4581879f0b86395a6ddca9119c2210c6a38ad91566387a820c5bf16e62ddc670892d17462dec4bb8fe69f67224470f4c358346369279ac48d209933666a38b951c3e40146a38e010b26359424f8cd91a662c0c5bc8b951d423cd464f8dd91be23384421829f0b4e2ddc5b98b3f16762acc61a8f311f662c3c58690409f673f0450e904d091a3cbc7d989bf0b3e2fec6f48db119aa) (ReplayFast.packedGroup 6 0x32d45838ee695e337c45cacfe91729408e6118ba8a0072c8c62a90029fd33fa45818b2320463204338901f0d9a2bc45778ee69ca3308c7b04fb5934a390a847cc01211d415e0c28ad897c33ce46804a35946a28c47534d9b9b362a945f08ff120ae3ed270dcd9b17c23ed470d8e51172d2eb66cd8fb4a10b366c8424e939b363a4a7e5cbad1f9535d66cd86571aea3fec7974af99b362be25edcbdb20092c466cd8b109d03366c7404ee79b363b9a79ccbad1e713a0e6cd8e829d1f366c7474e919b363a42775cd9b1dd53b266cd8ec89d0b366c7424f3d9bfa3cf2760cd9b1d812ce66cd8be09e7f37f479f4dd99bb240126a3cac9159a3eb26cdcd9b1fd2351c5818b272046320459c849f1c1209dc66b8c751795351e6cd90231902351c7f48b3316622ddc5b98b49192e2efc6538cab0b7e402c3388d1f165640b40658d9718c6316c788857d0ad23a6a5dfcbad1b362efc70790491fd22cac5a48c97204632046a385bf20162c0c84f4e0fa00a2eb46cd8fe916562d2464b8d471c1e195c1dd8b791f7a37648118c81177e33841b18bbb1cee2ddc5b98b3b1672411c805900f20a2316c338902d10d641345d98d06a01f2eb46cd9023201e2efa7dfc9fd1f7d2d268028b791a8e366c7de8dd91fd22d24670884316ee2dcc5958b0f156e2d145d68d9b161e3fa45958c3d204632045df90471fa641248288e2318c21fc45978b030daa370c8128de3001a234c5758d60968b402c1848b451b363fa48118c811606361a5a2d051152e2b646538f31168a19c481688911cc92bae4798ec2961f32ac5878d9b16ee2dcc6318c5b20a22bac8298bad1b363fa46a38bbf20463f4c805830916062cac6408e130ce22f2a829c2f70ad12bae5d68d9b1fd2351c5df90231fa6402c1848b031656320474d857d1c2619c45e54b0f961e366c6a38aeb2016414c6a5826117aa3f948028d9b1fd22c0c5958d471c1e195c1dd8b791f7a37648118c8119c20d8c5dd8e7716ee2dcc65384331796384c2be8eed1d36327c488904d183e39341d98c2f1ab13f967f48b0318ea366c7f48b2b204632047f24aeb975a366c5878fe91656408c6408bbf15d62ddc5b98b3b194a411c7e9904920a231843f88b0304c22f2c366801303aa3b7c6c58be519ce336c7888f4f1ad6229433185831c7232d2587cd9b093e3fa26cdd0051b36164c7008d4b1a8e2c3c69f8f4b161a34245ef8b79172a3a846ec8b7319b22f5c69c8e791a8a32645bb8ce1132a2a546668c631c5a2ef46d18a370dfe286c59f8ded14e23d8a50dd0051b36164c7008d4b1a8e2c3c69f8f4b161a34245ef8b79172a3a846ec8b7319b22f5c69c8e791a8a32645bb8ce1132a2a546668c631c5a2ef46d1903719a92cfe6cd85931c02352c66c8d3f030a2f5a7cfc90b1f3d39e666c8d9b0b2638046a58d3f17ae2c3c7a58b0d1a122f7c73c9005167e286c6a38b7918b62ca45878d9b0b2638046a58d3f1e962c346848bc920ce15f425b8cd917ae2e547508dd91be2169c59d8b3920ea3cbc6728a99205e41046538c9f15ea3cc469182e5083e38da73cc7c11f9d2cfe6a38b0f1b36164c7008d4b1a7e3d2c5868d0919b22f5c5ef8b950b4e335459f8c971cf2339445b8f2e967f2ca45878d9b0b2638046a58d3f1e962c346848bc9207a1b546718a1b167e2ce45d24a1b98b62c3c6cd85931c02352c69f8f4b161a34245e484b719b22f5c5ef87c11f9e230c50d90051a8e366c2c98e011a96336469f8bd7161e3d2c5868d0917be32343e08fcf16f2316c5948bc920ce15f45ca8ea11bb2169c59d8b391c763cbc6728603207a34d436a8d231d8e107c50e8c9f2081366e61e8cd9172a37c46a38d9b16e62c3c5868e6917ae2e2469f8a131a96340c5e48dbb167a41a46698d2319ce107c70f8f3115520b944018b1f163a3fac5978b2918b637247f18df3118626a41568de71d0e2c5c0c682271d1937ce8028d471aca2cfc5878d9b161a33647348b891426340c5e48b3b1b76334c5ca8df11e622f5c69f8d4b163a3fac1b08cdf16522cf48348df317163f8c40182e51a46107c6e1800d022631d45bc8ea11bb2169c5bb8b73211638dc4568f2f19f242545ee87db20993f8e8028cd91cd22f5c69f8d4b163a3fac5948c5b19a6339c59e90691b922cbc6a38b0f1b362c345c48a131a062f245ca8df11e620b94691841f06c2337c36a8cd11d76370c63a8dbb1aca30f45bc8ea11bb2169c5bb8b73167e2cec12b8df31f0e2e2c7628a4b1fc60ab47978e37212a15ac8264b1d975a40146a38b0f1b362c3466c8e691712284c6818bc9172a37c479882e51c3e334c691841f17ae2cf48349049144631d46dd8d6516f23a846ec8ce1053e169c5bb8b73163a230c1568de71a66327c6f48fc11e6a3cba58ecbad1842351c67089950b4e38dc68f88ad1e5e411c6bd4b1f963e2c7458c8b151a8e2c3c6cd8b0d19b239a45c48a131a062f245ca8df11e620b946698c751b762de433a88d31825421e3018f4899a733647348b3d18ea2c3c6cd8b0d1712284c6818bc91646334a59ecd47172a37c40c98f30a0d339a466c8b8918c231d45878d9b161a284c6818bc920d240146a38b7716e62de45ca8ea11bb22cf4826864d1cd233645c48d23083e2c3c6cd8b0d1426340c5e48df1210e351c1728f30a0d3170c7a84b3d9cd2))) (q (q (ReplayFast.packedGroup 6 0x23b42d54c419fd22e5c5978b25001a30dc57f8f3115fa1b1c62e8b31179638bc5b28ec318822d644fc8be5191627e47818be519563e8c7bc4cab98ea32c2645cc751bad2d664fc8d2b001a3c2459282570d322d6465c500b98ea3fa470283bb1ab6330c5cb8d650b262cc4700900b1a46107c6e181130ffe31ec66a8a8d191639dc6a58bcb09ba32ac7f48e050776356c6618b971aca164c5988e012016348c36a8bc51a6e339c009841f1b86044c3ff83611636338c75c8b2319aa2a346458e771a962f2c26e849f1606407c6d98c8115fa14ac22980951dce380c6498b0920fa3fa45838b051c0a0eec6ad8d650b262e5c5988bcb09ba318480d8e411a2e327c32689b5114e306c7f68b8d175635643e98c2f0e863c945e1507d9f9e399c610907d060e1f4c7958f171e4a1bb47c58fe91c0a0eec6ad8c7b1cee35942c98b9718c6123480d8db519ea345c1568f311ab211cc5fa8bab166e33ea7c5cb8d1e2234345d98a8b1ab20ab444f507d98fe41f2655ca1319563e2c7f48cab1c0a0eec6ad8cc3172e35942c98b311c02402c691841f18f639dc6a58cbd19aa2f2c26e9083060e1f4c7958b911e2e41fc77a8fe91c0a0eec6ad8cc31aca164c700900b1a4632ac66a9083060e2e4473b8f2b20fe1f4c7928f1718422a346a58cbd1e8639d47ce8e0f172a107c63d8e05077639dc66a8b971bfa0ab468f8e9b1e6234d44478c2d1c061bb45ca8b971bfa3c447268d0d193e2acc6908d349c1f356415f8bf51c1d3bd65c68ef518f638145cb8bf52092327c4048cf5175611cc7984ef59ab20ab42b58e349f173f3c630909f1ab23e2c77a8e031b7a327c3268b8d184630bc7b287d31e4a3c447264dbd972e36f47984ef581323fa466a87b71dea32ac70283bb1ab635942c98e01151a352c65e8f431cea3e745bc83950caa2ee46f68a1f173628b43768d6c9deb3fa46558e050776356c6b285931c0233546a586f51dea40dc5de8a3920c53e2e5ca8cab1c0a0eec6618b97166239dc66a8dfd1f3a2f6c64b84d3116e380c79787b716f2169432a907f17723e2c3434b799fd232ac5468e050776356c6b285931c02352c77e8eff1bda40dc51c8bbca13f0ab469788a71b2622dc71a50499fd2308470283bb1ab635942c98e011a963d0c73a8f9d1c1f382c3e08b9a9d372d8c6398f449e2322445bb4f859e023e12816cfe91c0a0eec6ad8d650b2638046a58fcea01731ec591900b11da31d468e500b972e3cc2655cfe91c0a0eec6ad8d650b2638046a5844d177f0f7c5de4c7b972e3dae0c98f30a0c726f43438cd5151a309c5cb8b3117b63d947b190631ed5285e7f48e050776356c6b285931c02352c7a18e751f3a158c3238b9a94273fa470283bb1ab635942c98e011a962b3a767c2b9206d3cce7c686fa9a1730b45bb4cc39fd2330c6858ecf1e653a7e56c8ab316ed3a567f68d169efb3be47be4fff9ffe2e5277ccb9515963ffa6b4cb771d5a3c9c7554b77972a2e5c5bb8dfd1a692b467f48ad1154a38047be8d689c0b2e5c5ed8bac9f8b3d0c7658fc5178132f65278a55177935a66b485929bb31ae45988dd89f773eec5ca501da03a2e52567d04f17ad2b2e35c8acb159e32f45b88b752065304635c8ddb167232f45b88b751b3535366a6904ea00b3fa46e9902115c92b5e5668ad71c332e5c7178bca958f3d8c7f48ae308ba2b1c66a8c271c322654183849b1f3a401479583bb156e35cc6ad81df10c235945438593182238047028d4b1fcd3866571853b08ba309c70c8c091df23a545288e9e9d2b3fa44218acf19aa3a5466a8a8510c235ca74acab71a1a3a9c51a8ca71f223a545098a1718f626fc02c8fe71cfa352c698900317a93be67f48c09158e2b3c66a8f9d200a0eec55b8d5b1aca164c7008d4b1d3e3d2c52e8e971d2a16947cb8d7310c23be2508ca1314222b3c15c82431d293a767f486d506c23b0c58d8aff20363afa5decda317792d2666a878f13e638c274fccd5156e302c5208e9f1f1e18545a48e9c9d3f33545208ab71816302477c8f011d3e16945a4c1df1ae53aae7c08eaa96e72f8c5eb4b77972e2d047984f9d9fd22e5c5ed8bad0776356c7d48bb49e973e747a54b31972a2a947ffcdfd1ffe3cc25e5cbcb1bb12cce5b78b711bc237625e5cb471e61382603c903e99ef2a7455184be9b37366c524cacb159e40ca7fcc59f1ff139ce75c8ce319261efa725c88b0552392a7efca9f153a3622578caf1168e2be47ef8aa51aaa2bb45d64db18e962fe46d8507b855a41ea57ccb95168e2d0469a8af9197a37f25f0ca5314b22f826cccb2504ae3662840ca8d21012f8e6308b2b17c52e6e5cd8e729f2b29247ca4f8796123e1a649cb0119252fbe5618aa117dd3cc65788cf71e6137f667b85a69f1725747c54f5796563d5a6dacc851b69381e5958e0698672cac6194f7794763dda80fcb03203d40965959024a0d718ac8354dd1952237426b3c0ad1acd30d65968c34a0db0c74836503d964640f268acabd1a2941661ef90589fe72c8c7f94f75956a3ac2677cb2b19dd3fb65468fec97bb2ca45ee4ccf9652333a81ccb2520713e965948fa49f8f2ed47e34ee596d23b947758c691ee9413e8278cc6a0372c1c5848b989efb2ce47be8af896872e545a18b4720353fc659c85a71fe232fc67b500589ba2f6c6ef4aef95fa) (ReplayFast.packedGroup 6 0x38bc7754f4594761e2c5e84b5d95561b546e18d230da6107c6d68e491c5e38dc5ae8ec9203a2dfc7a24e7195a2352c8274f0f98ea3e2c6328fd11a6e3c3c59a8c751f1630f46328e7715562a947be83bb1ce235646368c3916463d3c36a8dc30ffe1b4c7208dad1c5e2c1c7648e8118ce2dfc5e24f0fa0123c3c5ff8f8b18ca2a947be83bb1ab635942c98aab16ee242c80a8c271d5a306c67d8d169e1f3c3c6da8b231c853c3e6328aab1bb22b345648c4f18d231ac6eb8cb7203a0ca465d8f0f143315041608c4a99f733ec36a8dc31b6a1b4c6348c6b1d9240741608a1899f73e2c8014db595561b546e186d31b5a38bc1268ec89f1723f44ea901c9ce32a945bb829f15862afc00784891ce140ce5558dd9159a2b2430d85af20653b9633d8c3513f20d5c6ae8c4b1b5a04443d182d91dc93c5e54089951b6d41f66ed8b3899272a044ca8a8d184225147b24eb998b204446b74bc595fe2bec7614bd3995e294c52c8bd31e720afc5e04fa3870a3d625d1cae715d23a025a3cb47172b3df4608cc111e612f4e5e98bf51ff928565808afd142940ae540899520553d7e60d81ed1ebd3d9e22e8f669d67370c0068f58957b30ac8058abd1e9619240428eb3172a2e8a5f6cabd17d9332662d8ff519923fca7bcc085178530fe6128c3f16ed3e1662585411e6132ae6008ab715222b646558383105a3e1276bcc2b1dad32ae5488ab705c23432781cdd319fd322e6bc8e5896b32cb46d24e2f9b5a2e0c7244f4b9c0a0eec6ad8d650b2638046a58a4f1e952cc65cb8b3117960b041268e2e942f318c7f9505d98be3fd275dcebb19a24172832ca9120c93e267c486d4957338141dd8d5b202a2ae26e0cc2d06e63e325cacf9d17b603d45ca4a819b22402a5cac0791db935ae5cb8d6a9b0b36145ca4fe99fd22a0272bcfe91cad3ea67f48fa8966b3fa459a4d419fd23502682cd05172940567f4901497cf3fa45f34deb9fd237aa6fccdf91729349e7f48d269e5f3cbc5ca4d659fd23592745cfe91d153b1e7f48ec69e173fa47854b4d9fd22d3273ecfe91cf934d669a8b949d7f3fa475f4dd39fd2374a835cc39198201ac4458e449b7f28fc5118dbf181e29e255ccd371fa12ee65b28f889a372e5c5988d1b17953e1e7c38ec49ad717447984ed190ce2f0a744c4b71a3938765b286031c39342e6858e4ca01731ec8058ae715d23a046e185c3164631d468e500b9fd238141dd8d5b20163a2480a8e9f9a6e3f42744cb9709ba2cc45e58e89196e38bc62d8e9f1da218544a38fe9172a13745cb8b3117963a2465b8dfd1ad63cbc70283bb1ab6330c6b285931c02316c7ce8ed917723b6c55a8ab9205a39dc6a58cd51dae03045de8fd920d635447018095172e3cc44768c329da32e547f484dd172e2cc45e58e89196e37f46b58f2f1c0a0eec6618e2f156a33545488b751da22c9473b8ad90d2a18ac5098e031e6219c4581809511da395a74fcb95164a2cbc5cb8dfd16622f2c26e8c19185630c45c68d3516422d8c6878ff49ad731ec5cb8b3117963a2471784cf164a316c6fb800d1b863fcc7984c3f810a30b47264d0f987e343a744cb971d123cc462d81931fe53a267f48c5b187a38141dd8d5b16ca2ae48168b25165e33546b285931c02352c36a8dc3001a413c6a88b031d862bfc2708e811eb22c145848b7d1d113b465cb8f311fd2329c55c902d164a38141dd8d5b19aa2e5c5988d650b2638046a58bcb09ba316c7f988ed1b863c440068b8d209e2c846a88f5908a630ca55ccab9194e31745928b9716622f2c26e8f11171a26943268e431b8600343698f3116423fd45d78c691c5d2ae65cb8c5d16622f2c26e8ab9171a3b445cb84dd16622f2c55c8b8d18ba35ac6e18c411fe63cc26b5cb9519aa35ac13e8a13151e2e5c6fe890b1e5e1a545988e9f1e560b3c26e8bcb15722e3463485af16ca320462e86d319d632846e08c9f10d636b2768ce2f0c363fd40068dc318823fcc7984b538c9a36b2590cb9716622f2c30d85af1c5d421e5b18c6b210d31065cb88fd1e612ae65ca8d6b04fa284c5cb8dfd12163cbc5988bcb09ba2ddc6168ab9172a3fa45cb8e050776356c6b285931fa234dc6208d1716ee3cc434c8c2d1a3233546b5827d142637f44858f2f18ba2c945978ad716ca1a541dc8d131566251c7c68c8d187a2c8434c800d13f2370c6959003174e2d4c3538e4e96433d645c08b211b8631d45d34b2184da406c7408aff16022bec590874104092ae65998cb71fd22ae466a8a8f1c0a0eec6ad8d650b2638046a58cbd0d2a2b644a38ed11dae3e343e18a1714463dba687c6c71a1e31365828b091d8931065ca8c1f19aa35ac13e8a13151e2e5c6fe890b1e5e330c73b8b311c0a2f2c34a8e9f00f63c945bb8f31185a23b47148e4d195a18bc4b78bab1bc211cc0d58c7b199e30de6918e8c9ad73fa45cb8fd11a6e2c9470283bb1ab633545988d650b262f2c26e8d6b18ba27e41ab8be5186e2bec7738b05160e31d46584c3793f22f9462e8c37160a2c1c63a8cb09ad72e3c81c8d6b1c5e378468b85af07722a445c6896f183e3c445bb8ab3185a34347148f2500f530de7f4800d1e121b1c5cb8b25165e2cc45e58c3715fe2bf47988c41189a3b0c5b28e2f099e06ac47685aa98833fa45cb8b25001a30dc57f8f3115fa3c2462084cf0356)) (q (ReplayFast.packedGroup 6 0x3df41dd8d5b1aca164c7e88d371a2e39c65528b770cca2b145608a291ce12fc65688d4b1e8639d45528f7d0776356c7e3cb9b1f523f1a533ca671ec13c0e7818bf118b230746058ad11a962a945bb89951f162b0c6e18ebb18ca41ac5fc90331a0a2ef471082b9152e3d92561cf8b2005391e2558e469e073e2c78186d31b86400a781cc1d1f163c0c5618c1d18b22fc47818c6d17fa0aa44458db5055a34a47244ac398da2fc462c8e4919821e8c80e4f03954a3df41dd8f0297e330745528f7d07762fc45fc8f03154a0be4682804f17e2327c60e8a4515a2352c7a18e751efa0eec5bb85fd15822b0c5728bab1ab22fec5d78fe695cb307473b8dd3204228845724f039e062fcc5fa89bf1ab239dc6a04f0395a2352c7e24bf9954a3df41dd8bf91ab23f4473b8f031a6d2fc660e8bf1144226fa5f8c13b183a29145688d4b1e1e2fcc5f88bbd193a3502694c2d91a5141ae55582c1049a3a3a60ecc1d137e2ffc8358aa51efa0eec6ad8ad11a963f3c7e88ba314f634dc6e1901518be3e2c5948af4983b3f448358f0f183a3a545ff8aa51efa0eec6ad8b3514f638ac7c58c751c5d38ae80a8e9e983b3a545ff8a7b154a3df41dd8d5b1aca164c5688d4b16ee19945628ac11a6e405468b8c5f206630747568a9b177a141467e8e2b18ea32246418d9f16523aca787cad11a963f3a5dcc60f17713d765928f5c94f72a945bb8c2718423ab2710caa51efa0eec6ad8d651a8a3ee2717cc5920662ca47174b359d2a2cd473b8aa51efa0eec5bb829f15862afc64f856b1ab2288c7104e9595a2352c65e906b166a39dc7a18e75154a3df41dd8d5b1aca164c5bb85fd15822b0c7e28e95201229ec5de8a57173606bc7e88d371e1e345c67d885d14d2149480a8ee5193e1fec6be8baa9dcb31647c58ee51c1133ee5688d4b197a3d0c73a8a7b177a295c5cd8fd11a6e2a947be83bb1ab635942c9906b1f8a3c3c68b8e95201233ec610901520662ca47c58c5918ea3d3c2468c6499f72aac5688d4b197a3d0c73a8a7b177a295c5cd8fd11a6e2a947be83bb1ab635942c9906b1f8a3c3c68b8c591d2a40245bb82291c16327c7c58cfa9e1f06bc5528b770cca2b145608c1d1ce129ee8358ad11a963f145528f7d0776356c5bb899515363f4469b8a7b15a2352c74a900920d63f148198c5f15a2352c65e8f431cea29445cd8fd11a6e2a947be83bb1ab635942c98b770cca2b1456086df165238247c58c35001a370c7a68c832026345c60e8f0e94f7405461089451d5a29ec7b24e71945638aa809c257202538265688d4b159d3a568358ad11a963f1465e8f431cea2a947be83bb1ab635942c98b770cca2b145608e951c122a947be83bb166a39dc8358ad11a963f1473880fb1ab23a546528fd118c634dc6368db5154a3df41dd8d5b1aca164c5bb8665158a2b046438db520d640cc6d686d3000e370c70a8ef319f1321e80a8c871a2e31d41568b5d200538267f38a511c122e6c66a8fd11a6e318c6958aa516ee382466a8995198934ae80a8d2b1a2e30744f08f0f86aa38aa67ccb2917ba3d3c3388cf89ce33a548358ad11a963f1465e8f431cea2a947be83bb1ab635942c98b77045239c474a906b15a2352c7e28cbd1e8639d45528f7d0776356c6b2859316ee08a452880791736382c7e88c171842307469b90151a56345a738cbbd14ae03d45cd8e0b1fa2305c6108c1d1a6e36d463a90151a2e2ca48198e2f9e9e31966e18d2318c93a568358ad11a963f1465e8b351e8639d45528f7d0776356c6b2859316ee08a464f8c9d1fce294403c8b9b1c163f4460b8c21183a34dc7c58b23202a345c8198d192025327664f8e7715a2352c7a18e75154a3df45bb85fd15822b0c52b8b9b035e19fc5168c9d175541ae326906a975f295c2218b9b06de35f2632c6d318c936d635285d120392d6613e8b589abb2a945bb8665158a2b045388a6b19f934ae5929033165e095c7ac89f91c2a34ac6ae8c651b6a2ebc80e8b631a1d36d66228c6b0dfa40745ab8cb898cb2aac6d68c4b18d20444748506b9f162c8c7da8aa51efa0eec59a8e771d7635646e186d306c22c6c36a906b164633547c58c3d18ca2aac5bb829f15862afc6da86d31f1631945558c4518d231ac747901d0a8223b46259033170e32e474a8d371fa136d66da8dad1c9238bc6828ec918ce2dfc5e28e710f460b6480e8bab1e1e3d22738cf87160a3a02787c8f5191a388274acaa51efa0eec6ad8d650b262ddc4ca8e9520293aee6e186d30daa3e2c61e8c65155631b461c8ebaa0d73e2c61e8c65166a39dc5558aa51efa0eec8358f0f1ce23f1c7c58c6515a2352c7a38e711fa234dc7c58c6515a2352c5528f7d0776356c5bb8c95190226946d48dc30ffe1b4c6eb8c4f1b6a36b46829033188640526d4caa51efa0eec6ad8be31f6a2f5c59483df20293d1e7f38f471f16319459a8e77154a3df45bb829f0dfe2b0c55f84891b9a36a447a8c8d175626945668d2316ba107c6358e3708e64072566cbe31f6a2f5c54481ff1e893d1e8048f471f162b345648aab1bb231a46358cb7203a32ec2a082c118961b4c6e18a169e8f36d47c58b231f6941ae6ac8c6d187241ac36a8dc30da63aee6d68e491c5e3b246338b811f0e0b6475d506b98da3e2c6328aab1fe640745b18cc100d641ac7a386d30c1e) (ReplayFast.packedGroup 6 0x2db45b38cd718a239845828b109c8f22445a14dd5964637525dfcbc5160a3b9a787cb470776356c69b8d650b262dd45b88f0f177e345c7238dd5209a307c6978be515662d0a5f2ca9116e22dd470c836310862d0c6008891185a3f046868ad91c9a41941708cbb196e30a453a8ea714c628947b64d2f95222d1c1dd8d5b1aca164c7008d4b16e22dd470c8843156e2d0c4488ad9030a2b3a723cb470776356c5b88b751c3226545948fed20292efe5df8b231ba92efe5a383bb1ab63c3c6b285931c02352c5678bbf1c8e4052787cb470776356c4d28c611aca164c5b88b751c3226545958dd51e1e09f45b88b75168e0eec6ad8cff1ba62cac6ea904d134a318461e8e771aca164c70c83631a5e09f45978b6d16ce1ffc0bc8be51c263b147308b051d0534be69790311ab21f144da8d8517563bac7238d16a06309f459589a518c22d1c1dd8d5b1aca164c7008d4b196a413c5838fc92062004c0ea8ce719b62e9c1c28d60a0632cac4d28e6120622f22787d015151a33347f68c811a2e2c0c1308aaa9dd7307c3a18ed09bab26946308b6916ce19344358e491baa3d3a723cb2f1646318461e8b6d16d22d9c1308257197209b42038b1b1b863b141ab8ba710da35826e7cb6716d6391c6e74aa5985a2d0a74fccff1d3d3f1e3638bdc997b35942c98e011a963d0c73a8cbd1f8d40765a383bb1ab6405469b8fd0977f2dc45ba904d1c322654731cc23152a398c5338bbe9cc32bec57e8e6095a32dc45ba8e1910862adc54b8ad89cf7345c80a8cf787be40aa7f8ccbb196d408e54089951b1e35548118cba9be32dbc5ba8cbe9797265454b8f6497a72f4c5e54a4994922f2a6cdcd9b17953de67bc8df11fe210d467b4df18cae37c426e8e7b1bbd2cce7bc8b32999b33345e54e1797963de470b504da09a2f2a825cf79209542367bc908c997f3de465f4dff9bfe2f2a65bccb717953c9e7bc8f26954f3de45534d8f9ef2363a6f0cde117953e567bc8f949d5f3de47574ad39ef22b4a7d6cfad17952e365c68bca9aab3de46aa4e2780f2389a60ec5a3205533ae6348b65088e33aa7aec5af164a3d62629cc531eb93b466178ed09cc7308c54a8f6495e3182c7ee87f71a492ede2f09035985640d27b6c83d071602c47b78bb71ed92bb65e58aed15e2376c59c4e87987a2ca47434aab893e378a804cf791fe12f2e7bc86b91795386670c8f799ef240245558e63183a2b446a581a3159d2aae60e8b2918b63de48048aab203a3d3c3388aa495570d846e1800d183a2ca462d8aab17ba2fac2628eea954b2a947be83bb1ab635942c98e631a9a2f5a7bccf791e1e2d5481087f1183a29145558dd91ef239c46a38aa51efa0eec6ad8d650b262ddc1b18ac1157e33fc6e98f3b1786307c7d08d1696ab34dc5d88b54a04329145558dd91ef239c47318c1d1a8e2a947be83bb1ab635942c98b7706c62b0455f8bd7198e40847a08dd31a6e3cec5e18c1f1a2e26947d04f3b983a2ca473b8c5d155637645228d47154a3df41dd88671e763562738cad11a9639c47e74f79955637645228d47154a2ddc1b18ac1157e30947bc4e719cc630745688d4b04fa2b3a731cc1d154a398c738890b1a0a1a545528e63183a39c44858d051efa0eec6ad8ad11a9632f45fb8bf11fa234dc67f8dd316ee1bfc6408a2715322f4466a8c751aca164c539836119be2c6c5158a29145a39dc62e88430ed219945608ded150a28e47f38d671ae6380c654818f09a62e747518d171a32328c1308a1520363b9a5e8ca3b17a139c65558dd91fa234dc5528f7d0776356c6b28593148a351c7388c1f1d5a345a532caff15fa0922738cc1d15a22a947be83bb1ab635942c98d4b197a2fdc5f88fd11a6e31d47388fa11a2d3ab660e8e63134a3e8279dd01d134a3cec7da4a73983a2ca480e8e4297ef30747318c5d155637645228d47154a3df41dd8d5b1aca164c5fb8c1f18ea38b484c8d371a2e3e8460e8e6318ba2aac6ec8ad1154a29146a38bf71c5a2a646a58bbd146e2ddc421892d0dfe32044858d050d2a37b48068a7319aa349455b818315b12fde5688d4b17ee2ef47568a6b14ca31f451b8e63183a2a945bb86ff153237b463a869520122ca480e890b0f8a390c6e28cb49d5b2b446a58bf7177a426451b8bff1cc630745528b7718ea28847568b29203a2a0c53e8e4306c2370c6918d49001a2b1434a8b8f20112b160068c1d1652398c62e8aab154a2ddc4218ac51ae632a46ae8c810f162fac80484c51d1d357660e8b291a6e2a947be83bb1ab635942c98b770dfe37b48068c771aba345c68c826112992b1669b8c1d1cc631745528f7d0776356c6b2859316ee19945628ac11eb2322467e8d1897ef2ffc5528bf716ed398e7878ad11a9632f436f87c117e12e3e60e890b18ba2aac5928b8f1b4a13147484c1d954a3df41dd8d5b183a405469b8fd0a03b064c011901c9c13348c20f8e34983b2a5c60e8aab1bb229146a38c2316462a945688d4b16ee0d8c4ca8ac1157e38a47b28bc3194e32046218c99193e402470487f117c6035c1b08dc319ce1ffc0098aef1cc530765688d4b1f8a2aac6ec8a451a8e308c5688d4b154a2ddc4ca8a971eca299c4a28fe69e9301ac7a45031a062370c5d14bf795362fdc7564a6794ce3d92522ca4514423072522cc1d181629145f88f03154a)))) (q (q (q (ReplayFast.packedGroup 6 0x405481e84b718f61b546918e1d083e34d47988c2d1b820b9437d8d0b2016330c4df8b971e222adc6fe8de115ae38141dd8d5b192233cc6638d3718f62a5c80a903d0daa387469a8dc10a3e283c5498a99184a3772685ce291a162b7464f8d13192e33d274bc49f1d2d330e5cb8cf3152e2a645448de115ae3c4470283bb1ab635942c98dfd19862ae45098e7718b619c463d8a2f1e9e068c13e86d51e5e40b470e8c3f1a6a3e3437d5005972e251c7ff8f8d972e33cc54b8a991bc22b5c5b28f1120162adc70283bb1ab635942c98e011a9630b46e08f311f1a40145678c8d13fa2ae473b8b03093e31ec62d8d5911da3fcc3078c330daa02547394cf39bc22b5c5cb8f1120162adc70283bb1ab635942c98e011a963d0c73a8f4b19e63bfc6078c27180e3ccc30a894700f63b6c7928e4d1c52327c656896f15be2b745bb8f311f1a370464689f30eae27f48028a331fa22ae473b8d37164a34647018d591a2e23b4269888f09fe183c6388c7b18b639141308b23111611bc1ce8dc31e123bbc6cf8e251c9e406c5798d269c8b39146b18c49083e348c7e14f3399e63bfc6038c0f1bc23c448058ab715b234344f98add16ee3ccc7144cf39e22402c55b85a515b227cc6798b769dff3bfc5cb8c011ffd3bfe5408de115ae2d946338f1120162adc70283bb1ab635942c98e011a963e7477f8f9317da3c044df9005148628ec52088611fa239dc5678fe715b234dc593807b1e4a41b460b8c1f1846345c55c8c3d18f6400c13082571d3941b670283bb1ab635942c98de115ae2e5c7888dfd14ce2ae451781a304fa3cbc61f902c9bc32e5c788900b156e13746f08b33196e30ac8368abd20da13745998cb71e22402c55b878f13e63b5c4a38ad8957b2af475a8e050776356c6b285931c022a046148bed1646401463d8e771f3a3e4c77f900b172e2adc6a58dfd00fa19242f084151e023cbc7f38d59180230245338d351572330462d84cf001a37da75aceb514f23ffa55ed06d09ba2ccc65b8c2b1e22402c55b85a51d6e077c56c4beda01628fc5ff8ab715023e747c98f00a0db2e5c54b8a99151213745998cb71bc237f48058ab918b631ec2678a1320da19c48168f4f1b8600346fb8f2f0b7e2fb422c8abc998f2b4454c8a891e82331c5eb8b03047e170c7f4849f1ff140a6634860b15e238c464f8ca120513a5e5818ff89d13170c7444edda01628fc5ff8a811e963e745ed8edd1d2e3e5c7544a2f964a13745178b331e2238047e88d371a9638141dd8b971bfa402c62d8fcd0ffe003481c8a3d1a2e346c4b78c1f1e5e35ac03d8f25187e3b447e78d59134a174c61c8c611bae32c40b98ba31ef535ae82b8acf1e622c0c33888ed155528be5c68a2f15a22c946e18c5f164235ac6d286c71c2a421c7f98e8a945f00345174fcd98f62e5c6e18ff31e6128be62f85af1b4928ce6fa8bd9146628bc5cd501d9b363df2723c61b1fe93d766e1800d0daa31a47ae82571f0d2b465688e47203a2b9c5748e9f1f99407680e8e47165a317c5978c7516da2d9c61e886b1e9e1b547628b051621391e80e8c5b1c8e2dc43cf85c318652dc67238b7116ea41345a383bb1ab635942c98e01160640745948c5b187a2cbc63a8d4b16da2d9c827849f179240745978c7516da2d9c00686c71c263b146d98b0515fa3afa5e4cbc9093e2c0c80e8b2918b630f46ea8c25165e31d45b58afd1b6628040098cd11b9e339c1568f4f194e2a9464f80851a9e148c6c24bc997923f245828c511d263b144bc8fa51e9e2804297901f1b66068c4e690449d3f34c47424e47968e0eec6ad8d650b2638046a58e47159d37566ea8b470776356c6b285931c02352c7e7501da03a37545a383bb1ab635942c98e011a963f1474f8cd5151a2dc45ba8e19132a2da44a28db696d32da46664e9f9baa2d1c1dd8d5b1aca164c7008d4b16e22dd470c836316d2413474f8dd31a8a39dc7e28bb3168e0eec6ad8d650b2638046978cbd15a237546a58fc5164e2dc45ba8b69209a3a7c6a28c231ba638644968c9b1942148c81a8d85196e335c0b2808519763f745de4c9b98ea2dc45ba8e19132a326c709901f190235ea64dcb4707760ab464d8b7116ea38641148b6716d6222c7258d5317fa327c1d98e0b02ca36125d9cd5917663d9c5588b429a5f2dc45ba8b69209a288c6974f6798462d1c1dd8d5b1aca164c7008d4b16e22dd470c829f132a30bc15f905b1b6232dc5de8cbb10ba3d9a552cb7116ea38641b18aa51c9934be5b88b751c323f045a14b6995a231d46ea8b6916ce318c595886b1e9e370c67381130da6004c724901f091a399a588cb2b18c621ac63c8f4f15fa3afc36a4cd79baa2d1c1dd8d5b1aca164c7008d4b16e22dd470c8e271f89373e6ea8b6d16ce30ec7624db7968e0eec6ad8d650b2638046a58b7116ea38644ca8cd51b6e2ef2568ce47168e0eec6ad8d650b2638046a58ace9e1f370c6674e479baa391c5a383bb1ab635942c98e011a963f12723c7c10dbe32f65a383bb1ab632f27afca951ebd37566ea8fd096b331745ac505795322adc82b4dd596ea2dc46ea904d1c8e2d1c1dd8d5b1aca164c7008f0f164634dc67f8dd3134a318461e8b7116ea37548268cd5156e39dc6a58e1910862d0c7e08fbf13e6356456c8ad11872229c54c90151b9e2b3c237827d165e) (ReplayFast.packedGroup 6 0x22444f98ad895a33fac7f68bd4a0af2acc66a8a9117fe3f044488a251a1a0b847534c41985a22447264f5f98823d7a7c2cf8520ad398e6208e62a0472b448114bcb97964012533cc4114cd32ae7c28caa9c0b38145e74e519882394281ad03520092ede5db90049c4f389c80250659f0a41927f6cc411fd92eae5d58d5e9f9b3f346d84a7594ea4012563cc41158d33ae6758fde9d9f31047674b4999d62d22847d08f200928d651a9004a0b7416c8024de99f9a37a2844d08920093efe7df90049f833f048024f7f9f0a3dfa7f4cad11fd133166208cc49caf2b4472b4be795a22f9a838cf8520e142066209080a0ab41548024dd19f0a3742825cad120954236568908c9cd739ac8025037988240da536ca6d20094036702900c97d32fa4802503fa07e401282cd0592009420e6209082997f2b4465f4f839f0640126f7cceb1bdd3dd67ba90049ab335646af4ba998822ea2748cad11d213b265688ec89d172b447454ec795a23b1a785cad11e152d365688b4c9d473a8c8024e039c06357a6c7cad11b1d3ede5cb8fb69d633ac48024ea79d4e40126aacad11aa9332e7c28cca974331045d04cf1988233c27b2cc411ec93d8e6208f629c9b3d2c7264f6198823d82659cf4b196538a67a58e2896632cc46d74d2599d634926c4cceb1b112e4e6758b929b9b3f346e64d739f0a35ca56ccf8515b138c66758e309a273e146894d0d9f0a34326f6ce051bd92f6670c8bd894c331048028cd514c629847b18f6502324152608cc111ef928c65188f1d1edd28c651889a11cbd39de7c28ad89e8b38147a24d5f9cee357a7ebd005184e2a5c7eb4b2195a22c846fe4dd398823d826afcd5f1ba6426467f8d36a12331047b14f7995a235546fe4d9ba00a2aec6cd82c11aea16fc7bc8c3121212d4e802907d1f822be2509c8911ef92c866c78a9b9be232ea67bccff0b26316c62a8d4519ee345a80cca9b20312a0659c8e011a963fba65cc7a319712dde634824d1b5935be5688c63187a35bc2a087a31d92319c7c34f9d98d235ba7a5c36320093e16421900499d724b48024fcd853e401270cc76920092e5e21a9004988326548024b318cca4012702c6ff200b13748028b8d1c0a2cc46208b97091a386470284dd200a2e346318fcd19d5386670c8f8509ba40145c68c4118c62e5c6e18ff31e613e163698f849c0b2e5c6fe8f2f09ba40145c68c4118c638141dd8d5b1aca164c7008d4b1e8639d47a58f9d18ea2ddc5cd8b231e9e370c00686d315022c845098ff50dbe38647e28c6916a52a0670283bb1ab635942c98e0115022e5c6fe8f2f16ee26fc26e9005171a310463a8c6316463d3c36a90871e6223b469a8c011b861ffc1b08d491dce402c55b8d4b1f3a2ae46138a8718ea13748028b8d18c6310470283bb1ab635942c98e01172e37f47978b7716463d3c67380131b86044c6a58f431cea3e747a58b9b18fe1b7c5678e67203d2a1e7e2864d1daa3afc5888aff15fa2b3c1248c43147632245438f629dab2c145838e4096ef31d4773900b17fe28fc5bb87c114262ae48058ab715023e74613816518423b525bbcc7509ba40145c68c4118c630f45bb8a891e9e1b541b08dc3001a2abc5978b211fea38645b28bbf1eb92dde5bb8f8f1902288c8058a3f141e16fc64284dd200a2e346488ab71f3a2f6c52682b90f1637740eb84410a3e3bec76c8ef71da63adc5698d73196e01545b28d7f097e32847dc8b2121363f1a7dcce050776356c6b28d451f712dde5bb8f8f201628fc5ff8a0f190a324455b8a811f3a2a6c38c8eab1e263772509c4dd200a2e346208c6316523d3c6e18ba309ba40145c68c6316522c846208f4f1b8600347ac8b2f187a284c5818c79162241744798b0521093b9e26e9005171a31046318c3d15122abc7a78b2f16421b541b08dc3001a3fd470c8b65178a3b9c5828f5c955f2a5c55c4b779c0a0eec6ad8d650b2638046a58bbc9f1f28848058a3f17fe283c2df84dd200a2e346318c8519222adc5408f9d17b63e3c5bb8aaf17da402c2df84dd200a2e346208c631c0a0eec6ad8d651e963e745ed8c27153630a465b8b6516663a6426e8c29196e2ccc5408b65180e301454d8c271446402c51f8a0f18ea16fc8028b8d1882318c6428c91156e38141dd8d5b1aca3c4c78a8f191e363c7c7908f230b020ff2791cf231bba3d6c6ab84dd185232dc5998b651536309c80585bf200a2e346208c6319222adc7a58f9d17b63bf452e8bd11eee29ac7b88af109ba30a465b8b3316ca2a6c613900b0b7e40145c68c4118c638141dd8d5b1aca3cac1679029164236fa578cd7315ba2bc408282cf1db23ca46bf84bf19422ae45908b2921363b826abc5a5012235cc02a8ae315ba2b847b88d571c6234942448e5917de35e45239029164236fa74cc7991d3240a45908d451f712fb65f68eab150e1694048850b0b921b8c1348eb715a63c4c6b98ac71bba015456e8ae11c5a3dc47188d251dba2bc42448e59039230542c082711cb930567ca8c1495e3182c8028c9120162bc46458dee9b7f35147dc4f8f97fe2e5c80585bf156e2a047ce8ad90c2a251c03d8f8f1b7e3ffa645c0df17de322a75bd00b156e192475b8c3116ed33ae26e9005171a2cc46755005a00a2e5c6798a971bc22b5c788900b156e38141dd8d5b1bfa330c4df8cc71a6e)) (q (ReplayFast.packedGroup 6 0x2adc2df8ab115b22a5c5448db11b321b546e18c271fa22adc2df8ab115b22a4454b8d1319523efc6d88c111b3239ac8448bad201230648258b81202a34cc1568c491c95309e4df8c2720123fec50c8e111501366e6cc824d0582407253fcd99209628645d64c279b32318c61e8c6716ca2df45e28c4d1d7d2ac67e88c111b32329c5588c2714fe2a2454b8d9b18ce16bc5b28b7d202a30f46318ff30daa348c5e2841f189a3afc4df82e5096e409a613cfd11562329c6d885bf18222adc6cc8d731952309c7db8fd1184e16fc55b8d7319522ac46538db11822366451f8e6b1b362ce42d78b21202a01545c5888f09a637a46318ff311da2c8c36a83611b86348c7748d69083e1e8c83d8a4b1f0d3ede4df8fb7175a2ce4804904b1642319c5b2901500aa2e2c4478c3d18c63fcc4768b230daa0d847748bc50f463afc5828f86984f16fc55b8d731562329c6d88c01184e28d46e98a3f1cd63f5c59c8b2107722b1c7c88a109ba716fc55b8d73195230446cc8fb716722c841dc8ae300aa2b1c6e98cf10486305c60d8fe71a9638045ea8ff311da164c3d183611dd235944478b8a9f6f26fc2df8c111b322a7c54e8deb1f3633ac7db8e31193e028451d8c8118c63ff44d28dd7134a36646318c3d1822319c5b29071111e35a45958daea0e32e2c8388ff71fe62c8c3ff86d51a623b545e28e7c9baf40742a08dd71b862f845b94dd78ffe1b4c6eb8c4f1c9128c667f8fd09f53293c6b28592949f293c7008d4a949f29545278fe694a329447008d4a976b3ea45da4e6b947e36641b98fb71b3616fc1268d74a04f37a48134d999b3237ac7e88d9915da284c5d68b391cd63f4459c8d991aca164c7008d4b15da284c7c28a31202a2d4c5928c8d0f1e27cc53a8d1316422b3c56e8c5b172a127c3388cb3193e3822735ccd5204640548468d751be239aa6cccaed142636646038aed1b3237c459c8cab15222eb46c78a1315b234348328f7d1bb632a437682e1164232ec6008fc1171630a453a8b831c36223c82b8a631eda2e5459188ed18823a3460b8f4c980f335455b8c0719aa2adc59c8bad1ab6284c5a9908d20fa1e3c4f98d7515f229d46898ad9185a3efc5908ca900aa2b845448d3315ba2e2c6c48e311c52223c042869f1902305c60f8d7716962f541fa84db172a30dc7e14b4b9a963b2c4768b4a980f301c52488ed182129265448a13167228c47f58d4b1492284c7c28b390f1e27cc53a8d13164201545678b8b160602543388e5694933f047be4c0795b227cc7e08f7c94632adc54b8e51197234340ef8ae314ea2c82812c095204939ae5488a1319222b648328f7d0d2a2c8453a8e6b0f8602c45188c409be32acc7be4f4d9a463d32655ca13156e41947be8b21185a30a46558a74a047408c7b08ab51be136665768d991aea301c5248f9b1a963fac5098f6115663df2603ca49180e2a5c7f58d4b1fdd301e5098cd5156e2b644f98fc11ef936665768d9915da301c5098aa11a662b2c6ad8e5b15a22a446038a131596356c7be8f31185a2acc7268e2915b23434042869f09d632b43158695195235dc7b28b8b0d3215347f58a5b207200345ca8f0c95a32b447a98c9f0d3e35dc1569001172a2a445098ad91e62325c23990171b4e358a72dcd4b1f35366654e8a9f19aa16fc6c4808514262d245448d5b0d3e35dc64f8b9515963cc42398d691ff940065598f7c96932adc2df8ad8980f356c603869f1aee3df460f8c251846284c5508a5319223f045598c1116922a446178a3096932a7c5a48c811f363ff48008d4b0d3200fc1fa8d991fd5301e6128c23180e284c5508a9d14b2294c54f8c9119d62e4c2df86951cb604c47968f7d1f82415c7b74c2f8d2a2b62518cab31f82301c5488ad91a1a16fc170905714624152550ca9d154230bc4338dcd18163932639c2b904862ef27a4cc731e9136be5f08bd699732adc54b8ad89b472ddc7a74ecb9e862f047658a4d1b4529465288a571fcd3d865488c231ec2063c6864c598d323ae462c8689188a32e269bcab51a193a4e0848b20980b370c63a90789ea739346168f7c96af3d3c5ab8f52a02f2c9462d88ed1f852bee6a68bd695fb2bf457d90169d0b3b547424d69934a3ed46d390269c1338247a74b31983e2cc46028d689b2b317459783611b8635243ff800d1daa3a0457f90851fea133c6ca4e8796ca3a1a7aecb2f1eba3a4a79ecf3d17353f4669b8fd0972f3de46ff84c51e5d3f7e26283e91d91332e6658b209b632aec61886491d6137a66ad83bb193e12342b58de89fd330b48444e97847e170c5918fe91d2d357e5908f2e9bd335d46f48d32949313141f48a48979f2a4456c4cf789ae2b62677cae915ce316c6778d311d09286630d85af1491343e6358d0e96ef370c3698d2316ee3a4450c8c1094473df44df8a371aea1a545478a2315662b646538d731ba230445ff82e11d4e31d46148b21167233ac64f8c6319ed3f863248f7499ef2c8c7a78d23083e0b948134a23937e2bb47be8a231f8142261b990889b1b28dc6c687191bd940363c5900c9e833b2c7a08d3719ee3f825cac19317293e1e6338c3d18c631a47c35019984e351480c4c49832623b45918c49160a3fcc1b08d491d02401657f8afd07cd3fde66a8f7d157630446a58dc3164623b40c98ccf1fee3fac5768a971f82) (ReplayFast.packedGroup 6 0x2e5c6178bd716ae2c9459786d51d0e3df47e88fa9176a370c00683611a921b545cb8d650b2638046a58ab3164a2dbc5c28b8717d637fc7128c8104fa30c47f08ebf1d963e0c7ba8a6d19aa2c243e18bbd15222894839879d0a0a33dc56c8b9b1ede289c2ab8f1d1d493a1e743904c96af31d45ab4dada11a36b44358a131f3e2aa45928c5f1d0a31b46ac8fbf19aa35d462f8b2518f219c42298eb31e9d36b66aa8dad03263cc2743cb7f16fa3692617ca99185d2e5e7bc8b971e5e2b541f4904c9bfb37f47974e179f0a385c66a4dad9efa2c9462d8d650b2638046a58d551ef22cbc6a88f3119923fcc82686d51b86339c0068bdd1eb22acc6d68e8714263efc5dc8d589d0f335458184e11d0d395e3388cd51606114c72b4dad9efa35942c98d4d17ae2a6473b86951e5e242c7e74c6d98da15ac6d686d31b86285c7854f9f9f3e2c1447e89d51bb634d2582cb2518be2cbc687905d1eb932e6785800c9d973df46b2859319723b2a7aecc3d18be2c943388f4f16222c147ae4d0f801a343c6e18a171e15343e5b18d0e9f3f2c946ba8e8590d630f462f8b2f1f6a19344d286d51b8634c46b487ff001a3a147cf8bc516021d045458b6518562d945b189a503aa2bf45738467065223fc7638ec908e6064c5ad8b5f1f6a0d846a48e25099e1a246c98f7b196930ae36a8fb5032621ac22a82c71f763cc465f8d5518562fa45d28ca11d6135d67be8d650b263f3c65cce011a953f365098c9f0c9a15ac5e08fcd1ab135466aa8ffea11b33bc7be8d650b262e8c6e18d831f9e38046a54d059ffe42346824a2595222ffc6aa8fff1566343417083b91f5a30a46188ea7144a3e0a7e7cf7d1aca164c6a68d511f9d3ea67be8fa8976b2ed47becd5b142740741dd4f6d9eda39325dccc711771334678b8ab121052bb62268d9b87be2ef280ed01d1b362bb46688cd514263df465c89f31f8140767e88cd1203a2c8c80a8c751b362bb466a8d75116e2e546088f7d11da3474691841f14263f047df8c8d1a660ecc71a4d9b99a233546cd8d75116e2e54631848d16ee312c60886d31b2e31d47a88b5f19e933465918cd1172a30444768c751a3933466ba88b7203a370c089857d19a22eb4668901d17c22f5c7f78ffb14b2294c80e89a51e722a045e08e110b46420a7f7cfef1b463faa7f7cd4b1fdd2eb65d68b391ba2363c5bb8aed1b32408c5099065164232ec53a889b194239bc73687c51ca52dde5ca8d7518c62dda6d1cb231aea368c5768a131ec22acc7be4cd199ce004c36a8cd1164635d445b901d16063a5c3388d431b662bf46d180951d7e2bb458590231f622f4c69982ad14dd408e7e88aed14262a445d68dd1204640545c586ed1a1935d680e8d7516462d2466a8b9519fe35947678feb1a963fbc5d68b391b1e293c5818c050ce2127c1b08ce7002636cc04a852b152237445c5862b179d293e80e8ecf1fd6352c7088a4f14a22e545918acf1cea2a241b08b4919aa2a3c80e8ecf1fd6352c7f78bad1b1e2ce467f8d65172a35d434a8dd1184e2f3a73acf431cea1b7c3e08b9a9ba32acc7be4bcf979e35cc6e88a130dda32ec5768ddb171615047744ecf972a2d2466a8d75151a3b3c8408c731a962f5480186d506c2339c58d8013198a340467f8b95169233546ba908118e6352c5ea9003198a34c41b082611aca288c25b8e9717ae2e8454f8aa31f5619b47198b8b0c561bb470c8bd918ee323c73f4e199c3237d25d0ccd5198a2a3459c8ba11e7e19b47198b8b0c561bb46b98ab31ef9340679c8d01198a31541308b2314a62f845e089a51d262a7454f8695097638c2749ce9317ad340659c8ba1178234044d28deb17ae1a5425d8f63031e04246654deb98aa09845918e9398662bf4229901b1d7d31ce6ba8b4919aa3b3c7f78b3917422ef267fcfd1169233546ba901d19fe164c6a28e011d9e352c6398b39177a2e865468ba1048630347b18a6d1d2531ce2c98e011a963fba5a4cb95203a2d247f58d4b18e635946cd8deb1aea2c8c2df8dc30da60d846a486d519a236447be8db1182223b46248c111b36284c5768f9b18c6312c804864d0ad631a461d8d6e9893344c7df8ca91a6640141568c49200e318c2b58c4aa00f2bb47f489bf1f363afc8048b0b0c1e401a5a4cd9b1bd635d42df8dc30da61b547be8a97169236c45098c1115da318c6258c9f0c9a15ac6758c3b201231a46b74c739fa2164c7008d4b203a33fc6a28d751b2231cc7be8a971fc22b1c5908f9b167137ae5918c751a3a23b46084c05964619c468e88ed18213f866188fe0a03b40746028c5b165230f46f58a7f165e1b546e1800d20ba3b245b28c691b4937ae50b8c109b4b2f146268ec0980b23f4608501d98b62ca480e8c0515d22b9c740501da03a2d9456a8b6f1efa30445768c2d18b62ca453f8b2f187a284c5598fc1172a405c80986d51b862f1475f87ff001a31346d28c71190237ac69989fd19aa419465d8ddf153e2a745e989a512163b546ba8c9f172537ae7e88a131aca37ac2c98b391a2e2c8460f896f1c51407680e8c1114fe2e546644ee989fe223c7744b77891a2dda6d1cb9518c612346d14e6b878e36ca613c8ed1bb5312e6088c4b1b5a1504634901c95133ed47654ab1928a2ef255bc5531bd93f167138fc49b373df46cd8d751822366447e8c631fe6))) (q (q (ReplayFast.packedGroup 6 0x2ef482c80191f593f0e59182611f861b54532836097c71fc46988be29a930d846a48b1b0daa2e6c2c98e011a962cac6108ecb0fe234c46408f651ec6306c6448dad04c2406a610cc2115623d92801c86b2005302e5468c810bbe3d947b19037181604245de8d15207e357a532cb1b1a92406e80d8a651d7d3eb608c8ea6a0f32e6c8468f791462351483c859319aa2a347f68fad173628c46a28c63170a318c66a8fed151a2c8c5cd85931c0236b46a5826115da420c7b18ecb191231d46cf86d506c2370c435864d210e35243ff8ed51ad23b1c75f8b5b1c492e165c28bd69f5b38046a58dad18aa2e145eb8aed206e3d947b18bbd0232042451c90591f5a2b6c82a4e619c461fc4698cdc319ce34c43ff80131cc12e165818cd51fda2a345918c3d1736164c7008dad1a9609846688ecb1c461fc436a83611b86339c6988b1b1a921ffc0098e6119023d8c644901b1d7e38945c28ec918ce2dfc74e4f799ef235545748ae71d123b0436a4e8996463dac7444f7998c62ba45738acf1d821b52567c5c316463f0a83cd08d173641e45188d45159e3de47ce886b173642345188d451736164c7008d4b18c62cac73e8dc319ce34c43ff801318b236b460d8faf19022ac476587f11cc13e766aa8f6b15693de65678b9b211a28c46a2859319aa2c0c7bc8d551c02352c7ce8be714021b547ab8d429f3b2e6c2c98cd51f3a3fb46d64f79959e2c0c66a8b9b211a41e45188d450b263de45cd8a311a8a21ac5cd859318c62c0c66a8b2b18f219c424f852b08a63d3c6f18b1106c232045838b09163640ac5cc8dac9ef338046a58f79194e3f5c6408f171d9631843f88d370dda3cc470188ed204934de5818cd5151a34dc7d68ba91836344c6d68c9719b93de65cd85931c02352c7bc908d146235146218fd6956b2e6c2c98e011a9635545958a97156a3b2c63087f117c6370c6738d310ffe004c7308c810bbe42446fe8f7f1aa22b8c7f08fac956b2a5c6108ab11ec9400e6318b2b18ea3d3a62ccdc30da60d8458d86d518c6400c62c4faf952e3d9273ecb2b18ea3d3a558c85d156139867308faf1cf93d5e6408f171eae3b2a6a1cb9b0b2640ac6d682611c46420c7654c4399aa2cac78b8ecb0fe22f8c67380131886350c7974fd799aa2a347eb8fad156a3d9481b8c0d177a29847584f179e2e2ac2567cb9b211a28c46a2859317ae2b3c7008d4b211e329c7c28aed15aa3352847cacf211e36447e58b23173642345188d4517ae164c7008d4b152a31d48258ecb151231846e18d230ffe044c20f8c99213e404c82d8ac71f59423e5cd85931c02352c8468a311a8a2f5c66a8c9915ab2a547eb8fad15aa423c81b8a391779423e6ff8ab51eca3d8c08c90549faf04247b14acf97ae2b3c66a8afb10d62e6c2c98e011a9633548468a311a8a2a5480c8fd718022aec8478eab14ee3c4c5548cd5030a3d7a7ebcb9b0b2638046a58cd5030a3f5a801cb2318c630f480186d51b861b4c6354bd79736164c6a68bd69ebf2e6c2c98f5f152a3f2c7a18c911646335413090030daa0d846a48c991bda2f2c63b8a272096344460683e71d960dcc7e68ec716b635a27afcdad18363d7c6cd8bca9faf2a547e58c991bda289c7eb8bff1f512b3e846886b1736164c7008f9d1a962b3a57dcb9b0b2628ec57d4e0594762a347028bbd1c5a0f7c55b8fa89f3b2c8c6318c3d20061b541b08dc316361b4c6358c599d8e1e8c62c8f9c98d731ac5b18eb91b4a319c7644acf973628c46a28593159e36b47be8f5f177941e683c85c31646329c5748ae718ea347476086d49f3b3e7476450799d2e41e45738ae91f7e360c76086d49f7f2c8c6aa89bf1f7e2e6c2c98e011a963d0c4df908d202a3b345e08bd69f7f33546a88fbf21123cc48098c191862064c6ff8e8916ca183c7c44bc1978231547a08c1d1b593b365cd85931c02352c7a18ecd19263f6283ccae915ce2c8c6318c7520f23b0436a4fd799aa3f5c7938bb51f012f067e58e2d20962f02846cfb121193df67e88f7d1cf5407680e8baa9d572ed475550159efa40547e85013942635625cdcf7d1ac93ec67be8fb09c07284c7014fa9976a3ea45cd4dad9a2e3f42825cfa9176a1f04825508d9efa42345978d650b262c946d68ca7202636b46538b25211a3a1430d8f5d16ad3a166538e85164a317c5978d0f20ba3d72742cf7d1f9635942c98d4d17ae3ea45da8b251d0a3b2c3e086df1735404e6aa8c3d18b6404c5cb8d4d1aa23cc455688ed1fe61b541b08ce700263a1c6a48b8d19523ba466a90051b623afc70b8dfe9d0f3a1c5eb8a130ce230f457e8c331d7e02546268e0316fa18ac6ff8d731fc22a4466a50139fa23df462d908d1aca164c7008d4b171a35547bc8ca7164a404c68b8d51155a3cc44768ff319921b546e1904d19761ffc0068bdd1eb232046448b6f16b230d472b8ecb1e5e389c5de85050c1630cc63b8ea296df2c947be8d650b2635345eb8a991902316c61e8b2f16ca2f146d28ebf189e2c1c7e7890b134a39047978c9f0d2a34945708d729d0f2a6434a8d729c2f2df46264ee994260ee43768cbb1c062e0c774504b8dbe2e6a5abce851ae936b67be8b25211a3f2c6b285931b5a30f462d8b571efa35942c9861b0cf6412c2d78d4d1bfa385c5eb886b0c363d725abcd551aa22acc79888ed1a9a) (ReplayFast.packedGroup 5 0x32146578fcb1f0a412c6538ecb151234144d286d51b86348c7ff8be90ffe32fc5bf8ebe9c2b316c61e8e15093e19c47a78d351eb2405c6ed4e1597ae3f2c8258ecb134a3d3c70a8fcb1736164c7008d4b17ae2a648258ecb030a2bec6428c81121637b46fc8a2717d23dfc7d48d8d154e2ef45708a131532295461c8d59091237ba52ac8e90f1634944748a55149a295c5918c751e8a289c79e8a21147640345388a6b18ee317464f8def0c9225247e88167135238246538f849fa33f445ff8a3b187a3a2c6ca8fa51c86320c1308ca71fd22cc468b85931aca356c5ca83ba9d1730f462e8b2f1d161b546e187ff001a3b547408aff178a42145b28e471bfd3a2e7218ca71f0938565ee800d1c2a370c80b8e8a9eb32c0c5978b250daa370c6918ce7001a004c7ac8ff51b663a44479909c9e9f2c9462d8b2f187a008c7a78ec90da942368468d9119c634d46298b9b146235145978c5b165230f45488fb5160619c46ed88ed202e30cc55586d5012a0ccc1cb8e031d8637e43768a8b0c5635ca7daca9119c6314c7e58b9b146235145978c5b165230f46428caf17ae3ed45cd85931c02352c62d8a3716c6405c36a8fdf1bf21a54716900d17793ed67d48fb5134a2d8c0c988ed202e1b541b08dc31a463f7c3ff8df90d2a3afc5458d731dd2363c7ff4b1380462c4a764cdc3001a3fd47648b6118de369275fcbc51b4a3afc5be8ed5114e2c5a7dacbd70dbe3b2a5b1cddb1a69338e6298b9b14623514671802316c6164c5978c5b165230f46428fb51682376a7dacd751f6a269436a83611b86348c7ef8e1d178a36947a48b1b0ffe3cbc7488ebf188a404c5c18b87160e3b5472a89b5203a36b2671c60300462d8c62d8b29093e2c0c3388f4f0daa338c75e8fdf1c3a3d247b486d898a72e6c5188d450b2638046a58c5318b62ca40118fcf0daa370c6918e1d001a3fd47484fcf9e9e3ed43388fce98a7314c6d68d35173628c46a28b2918b62cbc61e8c851bb6064c476901719921b546e18ce71d921ffc0068b651eb22f146d28e571d06313c6388d75160e371c80989a51c8237e44da901da03a3d2c7754c5398a60984787800c99db180c011849f0ce233b2567cc5b159d3fc626283e91fe1423680a8ba30b86370c63a8fa4990b32148464aa7954e3be4757508da11a3de483c9019173628c46a28d551736164c7008d4b14623514631900318c62cac6688ecb0fe2302c698886b1c85400e8018a971a9135566aa8f6b1569406683c8fcb173642347bc8a311a8a40645eb8afb152a2e6c2c98e011a962bb47b28f63182e306c6448dad1f862a545768f651812305c7b190371c0a)) (q (ReplayFast.packedGroup 4 0x36b46408c551c0d36465eb8e63990a2e6c2c98e631c02352a846d08d1b22405466a8aa9157633bc6198e03190a19c424f8c5b165230b44488fc110f6344c646878f00aa40d454d8f6b17c638247658c9f184a393255dcbd7190a335455d8891030a2a6473b4d91a11a40546c88c3d190a2aa44488ab3152234343768c331c0530f65cd8593187a2f5c5478c85185a30044488fc1156634348328ad9185e0b846ba89a51f760e5c7f88fa1185229d46d690571d4e307c51c8f6c986702545818c5b165219c46198e6b11da2d340ea4fbb9f7637f44768193202e363c7748360987b2aa461e8bd717ba35d254dca9b1b1d30f662d8b29187a19c424f8f59202e333c65c8fa297bb32145548891156641946178bdd001a370c80b8cb897bb316c5ee8ff5121632ec6c78dfca11b423451890151746370c5674a31973628c46a28cd51c2a2c9462d8b9b0b2638046a58b2f168234d43388ddb093e2c0c5928c850daa339c0098fdf203e36cc6fc8c8104fa02542df8fc51d96380c5de8085056a34926edd0171bb538565cd8a311a8a385466a4be398b609f45f14b418ce2127c5818b410046180c5898ced1c120d84673880d1dc6004c84b8f72965f2cbc0118bd7164a32147e5904b1512341436a8fff17d2387465f4b2f97ae316c5978b25187a) (q (ReplayFast.packedGroup 2 0x2edc7118a9b04c214ec6d64b2b9d2e398c5cd85931c02352c5958c8518462a5c7b28c2119023b2c63087f11a623dac73e4e979d2e398e7318bd696072c0c6c88b2b151a32146118b9b0b263fb47b28dad1902380462a82611a9633447308eca9607364411f85c30f3e2c0c5468c8518462e6c2c98fed1eca) (ReplayFast.packedGroup 1 0x8468b031d2e398c5958a971736164c7008d4b184235246308eca96572cac5818e6319aa2a5c5cd85931c02352c6428c231ca2299c6108bbd1d96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000002200040082045000000100020440000000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000002200040082045000000100020440000000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b84 : plus l z d 84 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ _s 19 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j16.mpr trivial)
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
  exact peel_all [9,34,58,66,102,106,113,128,156,158,162,169,175,186,201,205,234] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b51,b53,b56,b64,b78,b79,b81,b84,b87,b93,b100,b102,b117]) rfl
