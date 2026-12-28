import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4276489)) (leaf 54876693)) (.fork (leaf 4276601) (leaf 55777923))) (.fork (.fork (.fork (leaf 54139323) (leaf 1010224360840251973481320742936)) (leaf 96218475782191)) (.fork (leaf 4506031) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 67627817787491)) (leaf 121510330736837)) (.fork (leaf 4522451) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 33538661785629)) (leaf 56351433)) (.fork (leaf 437603017411) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 127008828350631)) (leaf 69827243532351)) (.fork (leaf 4489679) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 737863646672391243276268879882)) (leaf 139104127393965)) (.fork (leaf 130) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 112706183602251)) (leaf 111610833232003)) (.fork (leaf 31339638497305) (leaf 4440549))) (.fork (.fork (leaf 57056031) (leaf 742796666782183246296282071052)) (.fork (leaf 1010224360840251973481320841240) (leaf 132506789388489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 35738356146207)) (leaf 52822711)) (.fork (leaf 53330676293661) (leaf 47245819920))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4440525)) (leaf 118211393167559)) (.fork (leaf 655) (leaf 140204578791547)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 96211495673871)) (leaf 4473241)) (.fork (leaf 68727060930605) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 95115071037483)) (leaf 85221614641283)) (.fork (leaf 138004481663099) (leaf 53332555735117))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 4538849)) (leaf 4325661)) (.fork (leaf 575) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 56367819) (leaf 1129071441495734758279226654792)) (leaf 4506085)) (.fork (leaf 48933703852101) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 23641312026627)) (leaf 4456953)) (.fork (leaf 4325697) (leaf 56335047))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 26941189365777)) (.fork (leaf 4506061) (leaf 133605898084451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 57072417)) (leaf 95111849811981)) (.fork (leaf 4473317) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4555261)) (leaf 1143928535577245169356555534414)) (.fork (leaf 1188499817268455153417153937504) (leaf 133606166782051)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 445120127705)) (leaf 67627683438675)) (.fork (leaf 53330676293663) (leaf 1138976170883411369896294056012))) (.fork (.fork (.fork (leaf 450892194535) (leaf 109410601984131)) (leaf 4391255)) (.fork (leaf 56531679) (leaf 135805324288227))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 22541666164743)) (leaf 114912455172233)) (.fork (leaf 647) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 633)) (leaf 54680061)) (.fork (leaf 101716973494325) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 1049843277800703140339202981928)) (leaf 99513654485013)) (.fork (leaf 4522497) (leaf 53188935))) (.fork (.fork (leaf 53017886822) (leaf 139103053717709)) (.fork (leaf 4301323) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 846815668756377456688769843222)) (leaf 69823350956063)) (.fork (leaf 4210971) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 4260137) (leaf 4506057)) (leaf 123710025162911)) (.fork (leaf 56908557) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 69826975031351)) (leaf 58383297)) (.fork (leaf 4489725) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 4506083) (leaf 57731139264581)) (.fork (leaf 767577834835439090877182820374) (leaf 4456951))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4292989)) (leaf 4588001)) (.fork (leaf 4292907) (leaf 57826173))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 127005338427527)) (leaf 35736342700049)) (.fork (leaf 69827243729007) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 112707257475149)) (leaf 4571537)) (.fork (leaf 128108608643271) (leaf 4260121))) (.fork (.fork (leaf 130307497500845) (leaf 681)) (.fork (leaf 99509627953173) (leaf 95110776004621))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 52642485)) (leaf 1247920940039705215139034103928)) (.fork (leaf 1252872095844639916863203786938) (leaf 4424141))) (.fork (.fork (.fork (leaf 4424189) (leaf 443777786579)) (leaf 136901614280857)) (.fork (leaf 18143888236565) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 16084304263614980227)) (leaf 629)) (.fork (leaf 14844279480323) (leaf 4522489))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 4243805)) (leaf 62128917192781)) (.fork (leaf 123709622493385) (leaf 72019286777859))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 140202833862863)) (leaf 1084509830362490931464203714614)) (.fork (leaf 96214716899367) (leaf 4571545))) (.fork (.fork (.fork (leaf 42145980485) (leaf 34637770743847)) (leaf 125909315919971)) (.fork (leaf 55530505150469) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 990414902064898750246649167888)) (leaf 1030033819615609697566438064160)) (.fork (leaf 123709890896077) (leaf 4555189))) (.fork (.fork (leaf 141302345490653) (leaf 117110136316053)) (.fork (leaf 54303183) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4489633)) (leaf 105015105675311)) (.fork (leaf 1064685864255900868649226977326) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 22541666164741)) (leaf 1084509830362490931463398277174)) (.fork (leaf 99517816021045) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4571575)) (leaf 445254361817)) (.fork (leaf 136905775308983) (leaf 817101480593356630685620125706))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 4473257)) (leaf 68725718491165)) (.fork (leaf 4424165) (leaf 4374811))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 141303956299993)) (leaf 45631544647683)) (.fork (leaf 64328477483107) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 1188490447982663666200514658400)) (leaf 866625127531766708720460480542)) (.fork (leaf 35738356211759) (leaf 53614971)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4505991)) (leaf 95115071070253)) (.fork (leaf 58384693) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 123709622493337) (leaf 1208304440598833875863278518376)) (.fork (leaf 40134925950981) (leaf 1049828770395719859609753681960))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 136904835670185)) (leaf 55253571)) (.fork (leaf 623) (leaf 4440451))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 643)) (leaf 74225826193411)) (.fork (leaf 96218744217647) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 58219437)) (leaf 123709622509769)) (.fork (leaf 66526426865689) (leaf 13745036271623))) (.fork (.fork (.fork (leaf 58384741) (leaf 4276581)) (leaf 55827081)) (.fork (leaf 4424161) (leaf 4440541))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 107212249784323)) (leaf 123705863954577)) (.fork (leaf 4587981) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 66528305913909)) (leaf 97318390243373)) (.fork (leaf 138003407855771) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 138005018534011)) (leaf 990414901474535384244131266576)) (.fork (leaf 4456905) (leaf 57252663))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 88521357615255)) (.fork (leaf 668530540958600925356459376646) (leaf 51132727140421))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 69827243663455)) (leaf 58006419)) (.fork (leaf 124802288099427) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 4489723) (leaf 47380054034)) (leaf 1267728283084220674327277207680)) (.fork (leaf 935920755438411884356153589818) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 99509359386645)) (leaf 55958169)) (.fork (leaf 127007083520135) (leaf 95119232573485))) (.fork (.fork (leaf 138003407790235) (leaf 4276563)) (.fork (leaf 122606352326811) (leaf 48934106603545))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 42334217674757)) (leaf 130304007577645)) (.fork (leaf 44) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4260201)) (leaf 1064700371882249584611865968782)) (.fork (leaf 4391263) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 119307817394325) (leaf 62125695688749)) (leaf 123709890928845)) (.fork (leaf 110511187435657) (leaf 440556167885))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 475322802985)) (.fork (leaf 464718308107) (leaf 802244385921482852506127581188))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4374837)) (leaf 137997233119347)) (.fork (leaf 58384665) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4366867)) (leaf 56138415)) (.fork (leaf 123709622509721) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 141304224686305)) (leaf 87421443301511)) (.fork (leaf 117111747322053) (leaf 451160662759))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 473711993635)) (leaf 113811198828687)) (.fork (leaf 57449295) (leaf 4309289))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 1084509830141125496230477217846)) (leaf 62129454227497)) (.fork (leaf 58203051) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 55450203) (leaf 58384705)) (leaf 463241732871)) (.fork (leaf 841863304062539150880236142612) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 64328745918563)) (leaf 53332689952847)) (.fork (leaf 128106594902153) (leaf 55417431))) (.fork (.fork (leaf 136901614280873) (leaf 68727732084845)) (.fork (leaf 5014110) (leaf 4260111))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(endC h 31 true (by decide))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 1143928535577249675704961974350)) (leaf 911196408632676376074215096368)) (.fork (leaf 105014032031895) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 138005287166179)) (leaf 455590388467)) (.fork (leaf 53959077) (leaf 688339999733882083300511727622)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 15971647750865510403)) (leaf 4358463)) (.fork (leaf 45636067449) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 841863304062557166928214392852)) (leaf 136905641074869)) (.fork (leaf 940910596906454227163330347068) (leaf 4489647))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 123709085556937)) (leaf 906244044492244896076461097006)) (.fork (leaf 464852542219) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 4587983) (leaf 4260113)) (leaf 55433817)) (.fork (leaf 871577492225609516479488393248) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 69825364418639)) (leaf 250)) (.fork (leaf 123709085556881) (leaf 54319569))) (.fork (.fork (leaf 57465681) (leaf 698225385127853240133640929290)) (.fork (leaf 138005018599603) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 66526963769429)) (leaf 124808194449539)) (.fork (leaf 42334217707533) (leaf 4555265))) (.fork (.fork (.fork (leaf 455724622579) (leaf 135804250415303)) (leaf 140204444672231)) (.fork (leaf 58399683) (leaf 4243755)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 53331750395921)) (leaf 122608365592731)) (.fork (leaf 112707257344069) (leaf 4571551))) (.fork (.fork (.fork (leaf 4424185) (leaf 56924943)) (leaf 15976151900248694787)) (.fork (leaf 80814775779332) (leaf 4211039))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4374835)) (leaf 1138976170883411369896697167948)) (.fork (leaf 53795217) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 4407727) (leaf 437468783299)) (leaf 58384669)) (.fork (leaf 593) (leaf 846815668756404478836625522758)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 72018481422339)) (leaf 131407143362735)) (.fork (leaf 4432411) (leaf 4334095))) (.fork (.fork (leaf 118208171532423) (leaf 18143888220177)) (.fork (leaf 127008023044231) (leaf 78624276406403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 61027123585067)) (leaf 443509318355)) (.fork (leaf 1010214688548219814063071363096) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 58384681) (leaf 29139004465157)) (leaf 1138976170883411369896696709196)) (.fork (leaf 123709085196433) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 139104664461493)) (leaf 96214716899343)) (.fork (leaf 4211071) (leaf 4260217))) (.fork (.fork (leaf 134702591025205) (leaf 55024167)) (.fork (leaf 35736342732817) (leaf 478275953455))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4555237)) (leaf 114912724066449)) (.fork (leaf 1049843277800734667185862017064) (leaf 4227421))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 53332287348761)) (leaf 122606218076311)) (.fork (leaf 100615985488007) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 4555263) (leaf 12644987756547)) (leaf 103915996749877)) (.fork (leaf 95117218521101) (leaf 55810695))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 96217938927759)) (.fork (leaf 4587977) (leaf 124807791796355))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 911196409186092210183895384112)) (leaf 98)) (.fork (leaf 4243837) (leaf 61028197523471))) (.fork (.fork (.fork (leaf 4538837) (leaf 58039191)) (leaf 69823350956087)) (.fork (leaf 105015642808479) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 461630923525)) (leaf 436126442177)) (.fork (leaf 65424633258023) (leaf 58384765))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 4227381)) (leaf 476799378221)) (.fork (leaf 1129071441495703231432567619656) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 1138976170440675999679115264076)) (leaf 35737953542169)) (.fork (leaf 4391239) (leaf 4227345))) (.fork (.fork (.fork (leaf 435992208065) (leaf 135805726941411)) (leaf 792339655980340863884071403552)) (.fork (leaf 4506001) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4358443)) (leaf 103915996995637)) (.fork (leaf 132503030833297) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 96210421899303) (leaf 69825498701855)) (.fork (leaf 99517413531813) (leaf 57809787))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 76424849481731)) (leaf 4260193)) (.fork (leaf 141304224751841) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 4563499) (leaf 99509896421429)) (leaf 5218380)) (.fork (leaf 583) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 85221748859011)) (leaf 931005867666333555936184696888)) (.fork (leaf 4235779) (leaf 463107498759))) (.fork (.fork (leaf 49796268086) (leaf 99513654550581)) (.fork (leaf 24740152582149) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4440571)) (leaf 46843117578)) (.fork (leaf 127008828317795) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 123709085573321)) (leaf 110510650499207)) (.fork (leaf 1059748007188411278803332268172) (leaf 13745036271621)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 35736342732825)) (leaf 4596271)) (.fork (leaf 1158785629363652716749034520660) (leaf 476665144109))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 460288582399)) (.fork (leaf 68725718556749) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 44531361898505)) (leaf 139103322218701)) (.fork (leaf 92918464454791) (leaf 56711925))) (.fork (.fork (.fork (leaf 53598585) (leaf 140202699514015)) (leaf 4473301)) (.fork (leaf 16079734143533146123) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 53332287348821)) (leaf 66527500640329)) (.fork (leaf 35737416622125) (leaf 4391257))) (.fork (.fork (.fork (leaf 4571561) (leaf 4407779)) (leaf 53332555735073)) (.fork (leaf 141303956300021) (leaf 53385567))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 87421577420827)) (leaf 136904298930377)) (.fork (leaf 57662313) (leaf 478410187567))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 99517815234611)) (leaf 4309293)) (.fork (leaf 1223161534459014884902752075886) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 68727732084829)) (leaf 95111044505643)) (.fork (leaf 464449839883) (leaf 26941055115281))) (.fork (.fork (leaf 31339772813353) (leaf 8246941245443)) (.fork (leaf 53778831) (leaf 466060649233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 66528037642341)) (leaf 4440573)) (.fork (leaf 113811198697607) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 125909316690019)) (leaf 4227357)) (.fork (leaf 4424105) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 34636696870927)) (leaf 101717107974313)) (.fork (leaf 53823291506) (leaf 121510599237781))) (.fork (.fork (leaf 112706183635021) (leaf 58384727)) (.fork (leaf 35737416605737) (leaf 85214097530899))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 53221707)) (leaf 1158785629363639204299945443412)) (.fork (leaf 140204578660475) (leaf 466194883345))) (.fork (.fork (.fork (leaf 53926305) (leaf 871577492225609516479219892256)) (leaf 35737416605713)) (.fork (leaf 35737953558581) (leaf 4211043)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 128107668906183)) (leaf 911196409186092209084383756336)) (.fork (leaf 68727597867061) (leaf 4538829))) (.fork (.fork (leaf 54663675) (leaf 4522493)) (.fork (leaf 4391267) (leaf 85222151577731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 40266702889)) (leaf 4210987)) (.fork (leaf 136905775554777) (leaf 43085619283))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 26940249612297)) (leaf 132506789159081)) (.fork (leaf 4227417) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 469148033815)) (leaf 51944013910)) (.fork (leaf 688339998553290462583100424198) (leaf 4424081))) (.fork (.fork (.fork (leaf 38790127635) (leaf 53975463)) (leaf 5218911)) (.fork (leaf 68727329169461) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 55630449)) (leaf 127008023060679)) (.fork (leaf 100617059377319) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 51809779796) (leaf 836910939368709853920291733522)) (leaf 87421577486363)) (.fork (leaf 4555177) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 56875785)) (leaf 53942691)) (.fork (leaf 122609976598687) (leaf 4440469))) (.fork (.fork (leaf 18143082831881) (leaf 4538835)) (.fork (leaf 139100905971885) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 8 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 443375084243)) (leaf 35736342749201)) (.fork (leaf 4358513) (leaf 4358465))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 61029271330831)) (leaf 807196751205625974773244248070)) (.fork (leaf 112711552868493) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 891386950410702958152473182248)) (leaf 461765157637)) (.fork (leaf 56187573) (leaf 51129237069837))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 140204577906811)) (leaf 440690401997)) (.fork (leaf 4227373) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4227369)) (leaf 136904835801289)) (.fork (leaf 4530727) (leaf 4227433))) (.fork (.fork (.fork (leaf 54352341) (leaf 56515293)) (leaf 4522389)) (.fork (leaf 101716973658265) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4440501)) (leaf 1049843277800734667185996464168)) (.fork (leaf 129207986053219) (leaf 5014111))) (.fork (.fork (leaf 88521357598865) (leaf 4456919)) (.fork (leaf 827006209981051255601953816590) (leaf 990405230067978467210733617168))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 131403384938543)) (leaf 4440531)) (.fork (leaf 453979579121) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 61027123585063)) (leaf 53331750412365)) (.fork (leaf 100617059360903) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 4538831)) (leaf 822024830477183337389646970892)) (.fork (leaf 911196409186092210184164016208) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 4374827) (leaf 112705378295877)) (leaf 141304358985919)) (.fork (leaf 4309265) (leaf 100615985504407))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 97318390276241)) (leaf 439079592649)) (.fork (leaf 4276537) (leaf 54483429))) (.fork (.fork (.fork (leaf 57285435) (leaf 110512261243017)) (leaf 4301323)) (.fork (leaf 4325725) (leaf 4571553)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 58384737)) (leaf 4596271)) (.fork (leaf 136904298930329) (leaf 53328528777233))) (.fork (.fork (leaf 135805190037703) (leaf 53002939)) (.fork (leaf 141304358985975) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 1257824460501553204927940493436)) (leaf 87420906365063)) (.fork (leaf 4473321) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 464584073995)) (leaf 53582199)) (.fork (leaf 48856629288) (leaf 4972590)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 827006209981051255601953849414)) (leaf 66526426882133)) (.fork (leaf 96214716899371) (leaf 4456929))) (.fork (.fork (leaf 4538769) (leaf 990414902064898750246649135120)) (.fork (leaf 434515632827) (leaf 127004935774343))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 114912724066501)) (leaf 4276521)) (.fork (leaf 1247920940039705221736103870584) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 7129)) (leaf 4391281)) (.fork (leaf 52883652708) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 88521357615247)) (leaf 452368769771)) (.fork (leaf 118208171548823) (leaf 54628696190))) (.fork (.fork (leaf 56548065) (leaf 123709890961617)) (.fork (leaf 4497955) (leaf 119311441764563))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 35736342749209)) (leaf 58384717)) (.fork (leaf 4292909) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 53331750412305)) (leaf 671)) (.fork (leaf 138004481728715) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 4424089)) (leaf 110512261111943)) (.fork (leaf 1079557465668652625655670014100) (leaf 4456873))) (.fork (.fork (.fork (leaf 48453926946) (leaf 585)) (leaf 96218610196615)) (.fork (leaf 80823433846787) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 438945358537)) (leaf 639)) (.fork (leaf 4276505) (leaf 56498907))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 1158785629363652716749034913876)) (leaf 46440415236)) (.fork (leaf 4473315) (leaf 141302345490641)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 55040553)) (leaf 653673446877058986333161201670)) (.fork (leaf 22541129293829) (leaf 41743278143))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 452771472107)) (.fork (leaf 4407759) (leaf 62129856716879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 104, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 57990033)) (leaf 56171187)) (.fork (leaf 851768033450251791294590943256) (leaf 58384695))) (.fork (.fork (.fork (leaf 4227393) (leaf 53332555702301)) (leaf 53332690051153)) (.fork (leaf 861672762837928402911926845516) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 649)) (leaf 114912858317001)) (.fork (leaf 58022805) (leaf 139104127590573))) (.fork (.fork (.fork (leaf 4391269) (leaf 58384767)) (leaf 38655893521)) (.fork (leaf 55401045) (leaf 138004750229731))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 72019286745091)) (leaf 133605897429091)) (.fork (leaf 48051224604) (leaf 44025258081))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 54499815)) (leaf 1178595087991454503742496538716)) (.fork (leaf 473846227747) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 53025075)) (leaf 4325755)) (.fork (leaf 4588027) (leaf 125906229502117))) (.fork (.fork (leaf 107211712913411) (leaf 1010224360840251973481186525208)) (.fork (leaf 4407731) (leaf 58384753))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(monoC true 29 8 (by decide))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 56154801)) (leaf 40669405231)) (.fork (leaf 767577834835412069279418597398) (leaf 4473289))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 66524279119897)) (leaf 4440493)) (.fork (leaf 85214097530891) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 4366867)) (leaf 4342043)) (.fork (leaf 141304358969569) (leaf 97318524526737))) (.fork (.fork (.fork (leaf 122) (leaf 55531042086981)) (leaf 4555191)) (.fork (leaf 54532587) (leaf 92919001391241))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 4243741)) (leaf 53332555767885)) (.fork (leaf 136905641205941) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 4325659) (leaf 4489631)) (leaf 4407803)) (.fork (leaf 51132727140365) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 97318389293101)) (leaf 55056939)) (.fork (leaf 4342091) (leaf 851768033450251791294456725528))) (.fork (.fork (leaf 42682916941) (leaf 467805692693)) (.fork (leaf 645) (leaf 140203773255855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 127007486189767)) (leaf 4555181)) (.fork (leaf 42686259806) (leaf 53401953))) (.fork (.fork (.fork (leaf 4374829) (leaf 4374849)) (leaf 136903762026697)) (.fork (leaf 4497955) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 4563499)) (leaf 4210959)) (.fork (leaf 66527500738601) (leaf 4243757))) (.fork (.fork (leaf 112713566560397) (leaf 1247920940039705221737177612408)) (.fork (leaf 1064700371365736244199323451438) (leaf 140204578824415))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 92919001325703)) (leaf 4522491)) (.fork (leaf 4276565) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 136904835899561)) (leaf 851768033450220264447797690392)) (.fork (leaf 635) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 4473303)) (leaf 91819355463811)) (.fork (leaf 437334549187) (leaf 29140078338053))) (.fork (.fork (leaf 4489697) (leaf 66528440164439)) (.fork (leaf 46732801122309) (leaf 4588003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 70] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 139103322218709)) (leaf 48934106603603)) (.fork (leaf 130303739125805) (leaf 53746059))) (.fork (.fork (.fork (leaf 4522401) (leaf 113810124972175)) (leaf 26939175854089)) (.fork (leaf 76425118900227) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 62126769446957)) (leaf 454248047345)) (.fork (leaf 50601672770) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 4571523) (leaf 103916265447477)) (leaf 54335955)) (.fork (leaf 1267728283084202655529647472768) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 66524279136309)) (leaf 4407783)) (.fork (leaf 4334095) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 141304224768237)) (leaf 14844816416771)) (.fork (leaf 140204713140347) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 133606435217507)) (leaf 134705544077493)) (.fork (leaf 439213826761) (leaf 24740957921293))) (.fork (.fork (leaf 44964896879) (leaf 125907840344261)) (.fork (leaf 96217938911367) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 62127843434573)) (leaf 57088803)) (.fork (leaf 469013799703) (leaf 4374825))) (.fork (.fork (.fork (leaf 4292893) (leaf 57629541)) (leaf 25839664226311)) (.fork (leaf 4211023) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 136904835915945)) (leaf 1188499817268446144018875940960)) (.fork (leaf 443643552467) (leaf 62129856700463))) (.fork (.fork (.fork (leaf 4292987) (leaf 4555257)) (leaf 123705863905425)) (.fork (leaf 4309317) (leaf 136904298930391))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4325753)) (leaf 120407194820635)) (.fork (leaf 99515801968661) (leaf 55990941))) (.fork (.fork (.fork (leaf 66527500640313) (leaf 1105924)) (leaf 24740957888517)) (.fork (leaf 665) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 5021876)) (leaf 139105067163771)) (.fork (leaf 137997098901619) (leaf 4456911))) (.fork (.fork (leaf 22541129293831) (leaf 62129722466349)) (.fork (leaf 57645927) (leaf 51133264076869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 1163730740281207899548793618518)) (leaf 98416693764227)) (.fork (leaf 866625127531762202371785605150) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4555239)) (leaf 473980461859)) (.fork (leaf 11545476112387) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 127005338443943)) (leaf 469282267927)) (.fork (leaf 57105189) (leaf 470624609051))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 47832447000599)) (leaf 136904835915977)) (.fork (leaf 792339658304644129070137081888) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 119311307448473)) (leaf 4530727)) (.fork (leaf 55528894341157) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 112713163448397)) (leaf 72018749874179)) (.fork (leaf 4276533) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 97318390292525)) (leaf 56892171)) (.fork (leaf 4374813) (leaf 87421577519247))) (.fork (.fork (leaf 55614063) (leaf 4227441)) (.fork (leaf 54494462076) (leaf 4506059))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 4 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4522453)) (leaf 1143928535060736335292688089166)) (.fork (leaf 461496689413) (leaf 42414448713))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 4309347)) (leaf 470758843163)) (.fork (leaf 55073325) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 577)) (leaf 85214231765019)) (.fork (leaf 693292364427837485998026178580) (leaf 58384657))) (.fork (.fork (leaf 40132468775) (leaf 4309291)) (.fork (leaf 4309361) (leaf 7147429601283))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 454113813233)) (leaf 58384685)) (.fork (leaf 58384725) (leaf 39192829977))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 1262776220732490710621275799678)) (leaf 57269049)) (.fork (leaf 455456154355) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 1064700371882249584611597336622)) (leaf 599)) (.fork (leaf 631) (leaf 43354087511))) (.fork (.fork (leaf 7194383321030331514884) (leaf 62128917192783)) (.fork (leaf 4391279) (leaf 50064736314))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(endC h 41 true (by decide)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 112705378295821)) (leaf 140204578857083)) (.fork (leaf 51407077454) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 4268551)) (leaf 727958917284696619459446849542)) (.fork (leaf 35738356228129) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 673482905652448238364382052364)) (leaf 53330676293649)) (.fork (leaf 53008689) (leaf 437737251523))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 138003542139035)) (leaf 96218744414255)) (.fork (leaf 69826572574767) (leaf 4391293))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 123705863954585)) (leaf 140202833862815)) (.fork (leaf 4522423) (leaf 133))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 118207768879239)) (leaf 4522465)) (.fork (leaf 57729259741193) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 1247920940039705221737177874552)) (leaf 579)) (.fork (leaf 53332555767837) (leaf 84122371432583))) (.fork (.fork (leaf 4440533) (leaf 5021748)) (.fork (leaf 58186665) (leaf 861672761804897222335639683100))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [8] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4489645)) (leaf 45501833335)) (.fork (leaf 62125695672361) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 54696447) (leaf 4465183)) (leaf 31339772813337)) (.fork (leaf 101716972740661) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 30239724216359)) (leaf 4407799)) (.fork (leaf 53332690018391) (leaf 4342033))) (.fork (.fork (leaf 55531042021381) (leaf 4538755)) (.fork (leaf 615) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4358445)) (leaf 4260161)) (.fork (leaf 990414902064898750246514917392) (leaf 4260175))) (.fork (.fork (.fork (leaf 476933612333) (leaf 931005867666333557036501762104)) (leaf 435857973953)) (.fork (leaf 4424149) (leaf 68725987057749)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4260209)) (leaf 4555235)) (.fork (leaf 52212482138) (leaf 141304358985967))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4342113)) (.fork (leaf 569) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 45099130993)) (leaf 965653078595662189055595044870)) (.fork (leaf 53205321) (leaf 4276579))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 53762445)) (leaf 69827243728959)) (.fork (leaf 136901614297269) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 140204578889967)) (leaf 138004616012003)) (.fork (leaf 4407767) (leaf 4276531))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4456849)) (leaf 43488321625)) (.fork (leaf 72019286728707) (leaf 67627683438643))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 46574649350)) (leaf 955748349207967563039883952259)) (.fork (leaf 68725718556701) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4456857) (leaf 51129505521691)) (leaf 4268551)) (.fork (leaf 4432411) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 125908377215173)) (leaf 4391251)) (.fork (leaf 29138736029701) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 53565813) (leaf 1064700371882245078263190896686)) (.fork (leaf 29140078370853) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 53286355050)) (leaf 4587989)) (.fork (leaf 444985893593) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 4325757) (leaf 54843921)) (leaf 1129071441495734758279361364040)) (.fork (leaf 58384761) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4407755)) (leaf 653)) (.fork (leaf 641) (leaf 4260119))) (.fork (.fork (leaf 4407791) (leaf 172)) (.fork (leaf 68726792233005) (leaf 16084238292916330507))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 130306155323469)) (leaf 4358525)) (.fork (leaf 95115071037453) (leaf 4243813))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 657)) (leaf 119311441764553)) (.fork (leaf 123710025162959) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 68726792429613)) (leaf 112707257376845)) (.fork (leaf 4407711) (leaf 139104933028021))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4235779)) (.fork (leaf 129208120270947) (leaf 55237185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25545a24b8795c220fc30e84d716fa2b8c56e8ad70a6e0f9c5c38b3312e62cdc5718add048a05bc32e82ef167e0fe415e83310a2e109c12e812117052e1e155802b06d6097415e8121170b28ac5aec37316ba07425c1c49703a12df64088add16f92e0612886f7158a2b2440b4b7f90222df644181d096f721f41d94b79939207fa5bbc3250df214cc4aa8a95043e2dc25bac5770a6e0f9c515802b06d6097415e812115b6125c0e84b73916e16ac1374b7191d62dc44d689af10be11b4038842096e32cc440480ed0e6e01c442f89b308d92dbe5998973048a05bc32e8b4296db2d945b684c3123e14cc0578b4e96db2d9426180af13ce09aa5b5c60716cb077c5b4c79d043e23ac5b38b69135e26cc5b24b6996d20a3c368879d05f6087c49c807114e211b25b4c0ed0842202459889ad10be29ac536846d1272174c17d86d096cf26c44da8b6592ce2cc442f8b638e6e20225b0c9fb12812d7e155836b07cd2d6659b81d7014a1f0c40d86e112c624cc26b8b590722160421586670dea04541438add15c6074415e851704ba2b5c090837316bb125c39f4b59966625cc59b8b5907f20aac198824502de2d4c32e81211686097428b82bc96b70f7419281010dca25ac2a880cb1196038c3fb4b598c3a135c5ab802b04ba048429b8b5307ce0cc41b583f9057a2c641774b57902215dc441873f16a12d561d9846c96a7054c21385db092e2d461b98ad103a12d3e5a28a9512aa11b410f8070969b088402a4b4b91ce2d1a5a4c5cf168f1b8c1e24b45952609ac4f2893896872c345898b4187ae293c3794b3f94a2294c59ec3d716161bca59dcb3b15be20fa59dc2bd14a220fc58783d69673074456c883e966f243459ac899166725cc18a4b318c9e152a597c7bb09c92cb60b884e49657227c2724b298b261392593c6ef09c92c961e984e4964700bc2724b21928e139258fc62f09c92c7610484e4963713941d0819a9633139446c819a962f139413e819a962b1394390819a96271394207819a962313943f7819a961f1394273819a961b13940d0819a961713941a3819a961313941f2871c960f1394059871c960b1394492871c96071394307871c960315042df4aff83e216fa57ec6ab0b7d2bee38e864709c92be638e830b09c92bde38e87ab09c92bd638e849f09c92bce420871c95e3074c38e4aef80661c72576c94d0e392bae319871c95d30bc438e4ae78f221c72572c6810e392b8e38e87e108192b8638e818d08192b7e38e88c708192b7638e826d08192b6e38e871108192b6638e83ff08192b5e38e893d08192b5638e862508192b4e38e82e308192b4638e878108192b3e27281b901a92b36272835901a92b2e272898f01a92b2638e872706812b1e38e841506812b1638e80df06812b0e38e87f506812b0616685be957f214c2df4abd8d3616fa55dc0410b7d2ae61b685be956f16fc0168278956b16fc3168278956716fc23c8278956316fc09b8278955f16fc2ac8278955b16fc1038278955716fc35c8278955316fc46b8278954f125406a4aa58aea0352551c22501a92a8636b80d4953f0ee406a4a9d80f2035254dc8f301a92a662ec80d4952f035423387ec952b035442e87ec952703542a187ec952303543958340951f035420b8340951b03540708340951703543fe834095130c8c2df4a878682130406a4a85868205ec06a4a83868222b406a4a818682168406a4a7f81d60d0253ec4fb068129ee4c8834094f319ec1a04a778faa0d0253ac34110b20002539c34103d60002538c34107160002537c34100920002536c3410c860002535c341060e0002534c4410335299e087819a94cb20e40cd4a638a3e066a530c3710335297e031819a94bb23740cd4a5b8b8a066a52cc19b1346139252bc19b0d0e139252ac3390335294e0cd840509c929460cd82e709c9293e0cd878709c929360cd879f0819292e0cd8491081929260cd81510819291e0cd8881081929161df82789487021413c4a4191fe09e251fc5e704f128f6150827894771d1413c4a39918a103251bc5b1081928d6134840c94671c342064a31881a11ac38e4a2f881a152438e4a2d83ea1032515c40d04721c72514c98104f1289e0ac8278944b221c13c4a238afa09e2510c22f04f1287e36e8278943b0ef413c4a1b91f209e250cc5e104f1285e14e8278942b1d0c13c4a1384f2017c2df4a1184f2236c2df4a0f8b8209e2506c27904fe16fa505c279082216fa504c27901b216fa503c2790fe216fa502c27909d216fa501c279034616fa500c279001216fa4ffc279134216fa4fec27909ba16fa4fdc279019a16fa4fcc3df04f127de45e87ec93eb02fc3f649f38d461fb24f8c95f0fd927be32287ec93db0c243f649eb8fda020c06a49e98bca1fb24f3c7ed063603524f2c7ed0f7a03524f1c7ed096e03524f0c7ed08d200024efc7ed025200024eec7ed0a8e00024edc27905ea16fa4ecc14704f1275e43c827893ab159c13c49d3842a09e24e8c6c704f1273e1d68278939b000447087ec9397000414487ec939301ec00049c791ea00024e2c5dd0001270e00f80009383197c00049bf862e00024dec7b7000126ee000882d068126e60008519068126de0008789068126d6000886b068126ce0008557068126c6000839f068126be000805d068126b600088d50681) (ReplayFast.packedGroup 6 0x33464468143050a33e2671c81d0b521d6446089af13f6250438a890f0cde16dc12384eb135a307c4f187c507b2309435f876d13621c94141806518761c0c4958a290c2226fc5d18ce3059620742d48759135e27ec4a08715121e16dc12384eb135a307c4f187c507b2309435f876d13621c941418403055a175c331898d13fe28a42838611137e2e8c472892314aa28ac5238a4d17722f1466f8cd099c722cc671804d14a933ee269864899f3252c5ff863099ef1c4c3c14cf596d20ccc679c91f098610d44488cf180b21fdc097872d09b61002677c72d086a136c4488ced880204bc02c4ceb86be0552674cb1116360f5c5afc83f16662d7c29b4ce796d632ac2c58333193b327411f4ce595222b245668b070349338e6218715121e026420182ad060626345238a4b149a2ee43aa8bc5188a1b6a670c0f11185337e62688a299bb2e2c0fd4cdb99a60eac6558ca7152e29b45378b69050e1c3c1bb8b930c0212e4282823702862f9414280871116057c16a892f01b6073c0d2863099b31b94065855112d5335e39f84d6967707940908b3b07cd32fe0348961197e1b0266acaf706b9334e66584f30fed33466288424999f14b4514885b0d7633360f688f1141d332e2da8cc9927e07f432983c916d533164b3885e9673331c59d83e703ca2ce415e84970e7e3312663cadf107d3316515837315a620fa661c81b0f853306269819c997f1d5c16c4cbd872e1ca2645ca89191532ee5f4819699732b740e84cb787ae1bcc62b858c996b2a2c5478a9118021e34364812d021932ce3fb81ad0e5a1f92655ccab135a217c2108b6d086a1b944b585510196232c07187f69963295c1d24a05901a28141494caf89c629e413a4cad94522e6c49581ec99572cc440480ed16da10d4372896b0aa2032c46580e30fed32a66338938994f247c2618435194b1b943fb896b01c6154446580ca994729ac2364ca18a661be41354c9f847e32764b585510196232c64dc0e30fed31b663689a89933311c20e826b006228a45cd86d303d9325e620828510ae2f9409e4c9581821a92649c02100d1321e1a18c87031d32460538c8f86be0cf25b3cc090fd12d564db8b5516cd32362c587e8991718a40c74c8994de29cc5b84c87917606ca642ca8905ca320c63b88c899072a24580841d05ca1daa640c33b135131fe55e8a89158e2b0c4648c77109931f63ab892098f70d7c1e54c798a5a2d1a63bc9210eae267a63ac4d309e131ce3998b4698e31d5c0e74c6f8c3631b619d801296ef2ddc5a24c6b806e1b141bb828714de29cc5b8818b043e2e2421a86e512d6154406588cb01c61fda634c91f0a65319e4aa821e96d7062c411817d16d5317e62f883f16360bba632cad715ba0dcc0e8888301e12cee41f8adf161e2c5459d8c570de6293c5298c62967719c421c82450b1a0aac1b58b3a98c70f5c15e8b3305560daa630cc570de5317e5c1883e96bb2b5c56e8b5c97072b645708287022a1bd4333842b0b020e441fc83311706109a62ec24505560dac1f383850a6e249c41f8985161e316e21c858d07ad31660eb80a50f86206c37089631266135c2bb8b7d084e0cc41fc83910b0210ac33386f5022a0a1a62bc9730cb92cce599816e966b2cd404b4b65815e2d925b4c84b16d12d1e11d8b4698ab17c41524c538e9210ba628c0fd103d313e28581c6989b0d9c0134c4b92fe19aa624c3210f91311e25f8178988b22ac2cf4c4384a21bda620c3db015530fe48c8602987b0afc3b24c3b8896045a61cc37b007130de4a88636986b0bdc3cb4c3389120522618c2190d9530be1d7806c985b03a44014c2b89ee06da614c355002d309e4c58676984b0cb43e84c23899e060a610c8b70b55307e1308704983b0fbc05d4c1b898e2d2a60cc1811695305e45a8b4a982b16945a54c1384b62d2a608c6ff1695303e5a583c30b7d30362848b4a981707145a54c0986c62d2a603c31f169530163e38b4a980712f45a54c0185162d2a5ffcb4b0e5e2d225fecb4b01ca2d225fdcb4b09ea2d225fccb4b036a2d225fbcb4b06a22d225facb4b002a2d225f9cb4b130e2d225f8cb4b0ce62d225f7cb4b06522d225f6cb4b099a2d225f5cb4b0dd616fa5f4cb4b079a16fa5f3c64f00d52f962e48b4a97c7193c22f834097c31a4c5a44bdf87062d225eec03f16912f6e4ac8b4897b318fc5a44bd785fa2d225eacb49005209e2514ca2916912f4e5a4866d04f12f4648d8b48979f18145a44bcd85822d225e5c76716912f262268b48978f04645a44bc5908e2d225e1c52f16912f060ee8b48977f0df45a44bbd969619e45a44bbb96960cbc5a44bb98fa62d225dbcb4909a22d2a5dacb49030a2d2a5d9cb4911722d2a5d8cb490b5a2d2a5d7cb490e0e2d2a5d6cb4b07e22d225d5cb49017a2d2a5d4cb49125a2d2a5d3cb4912ba2d2a5d2cb4904ae09e25d1cb490df609e24fcc9f916912e865a4826716952e7e1fd8b48973b031c5a44b9b926a2d225ccc2df16912e5e3bd8b48972b246430180d09727180425c8505046e215c0a14b5b96b604725c8c75f050d2e3e5a5879b06c61f8c2f58b8d80262e2e19d84a0966f2cdc59989730056145c15582bd048a05bc32e8b3e96f72d245148a2516992dde1928a7514e629bc5bb86f9127214cc4db8b670c762dec2364b8996ca130c48f80af0a66)) (q (ReplayFast.packedGroup 6 0x14f40f688c1135a307c4f18715121e1f141ec80990cde20746714b859a3a02943e1881b0dc22e14213857719d20bbc68a8d1f1a3a09941c8854507f2120c00e8d3a970b02943e1881b0dc22e1419880c50722151430e84830cfa34ee24c803099c7338c69d4d2f8a4a34bc3628ce7031533a658c8ce90579345644681430afe0e2424180310d5a00741fc4b85911a050c2bf8389090600c4356867d0c3933be251842a9a4b2cec3ac89bf038626f451489af13f6250420182ad0a7a07b438185a9188e26b460f89e30e2a243c3e283d9195a2074283876d0596184460e8d2519de29bc56b8add031632ac362803716962e140c58a6f19561b1401b8b4b16fa322410f8b89086a1b944b58551019626c453a893912aa14cc5718ac9158a26bc4fd89410b6e091c2758403055a175c0958a55057a33a45c383910fee34540eb856510ee3424679872d08a60ccc3f2870f17d22aec60487e9067a0b540aa8d41045133be59d8d25135e27ec3ac8941135a307c4f18715121e1f141ec89bf038626f45148403055a14f40f687030b52311c65685b7048e13ac04c85d7060604ac4c689ff103a141c3b682cb0c2230745d1828719de30d46718d2f014a1f0c40d86e112c6350c5158a471492292c5268b5317720cc45dd8a9705de24cc1fc84d707221ab42c0888d0856050c33386f5022a15946288acd0e7e125c0e88443090620c469086db02ce248c39d4acd945626b41b98beb1836062c3fb872d09b610040978059159a2aec3f48c8f1a652b36199889119e610d45b48b6d0e1e10845f28c9710be121421f8cfb010d350e52a8c511a5933be59d82871a4a26bc4fd8759128226b460f89e30e2a243c3e283d9187626fc0e189bd1452100c156853d03da230438185a9188e32b42eb89ff103a141c3b682cb0c2230746288cef014a350c3e18a2b14a6206c5a986e10662258c56682ef1a520fe4499877705b20e4433e82d5125e223401888bf1242050c14288651a662ac4559876b150e2be43854d4398a226bc4fd8759128216dc12384eb137e070c4de8a2908060ab429e81ed0b5229544d68c1f13c61c5448787c507b2175c4ff881d0a0e34b26a0cd1b061a06b268ac9ff1a2a34b269fcbeb18361f0465f4d2f96d614943628d2f15760ccc11f896b0aa2032c46580e30fed34be697818a9a7b1d5c3594d3b9876310c47281cb14c222ca697c6c51a5e323c53fcb6b194e2da453f870e9a73098c4984d3382aa0eec62780ee959b2b345888b17163634cc1eb86f3107e2d5c69bcc570a6e34d62c683e7087219c2694c0a50f86206c370896312660cc433e83f900620e444468d29028534ce05287c310361b844b1877909ae1f7430e8031072222346688143039e24bc16c8d29850a34a2698c6970db1327e1f3853699df26b429286c503162dac6778abb193d326e64d88ca9a5f332c66486c502aa08a43fb84f301c60c3410981911a3606b267acc0f106533be5b58cab194e2da43878cef05aa0cf453f4cef8e6a121420f4a7f96ce327e64f833296cf2fa45b34d1798e21a2a692cb3b135a307c4f189af0eb227ec4a08715121e1f141ec89bf038626f45148403055a14f40f685a90b6e091c27585d7131a27fc40e850705962e8c0c58ce71a4a0a1c68b8af314fe217c2108b6d086a1b944b5855101962a5c17781d1092e109c19883f90722160421586670dea04542b2887718a234b452a8a47149a2ee43fb872d09b61f94200812f00b2224419982430e522efc0d64d179a4a1d644df81c3137a28a44d789fb1282100c156853d03da1c0c2d48cad16760b2c0c58ce70d8a0a1c29280a50f86206c3708963137e070c4de8a29135e27ec3ac894108060ab429e81ed188e1db43088c1d135a345c5158b5306622a5c177893307f2135c33e839100621604446842b0286199c37a81150aca219414281ef05b224bc0e786c119de074424b873f06e62fac57f8c1b19e9345e4d68c1f13c626bc3ac89fb12821c5448787c507b2100c15685b7048e13ac2eb881d0a0e29540268c511a2d34b602680ee9a570d7c14f4cf5992e01a4387802119e933be44b89710666217c2108b6d19de1fda694c86503dd349e097805911212d266178b489a4b0b2c4d68c1f13c626bc3ac89fb12821c5448787c507b226fc0e189bd1452100c156853d03da1c0c2d48c47195a16dc12384eb0bae27fc40e85070c22349459d8ad715ba074424b8c1d0316339c362803716961cfc1b98a2b009a2952692cc5101dd348e499896296972b245628ac30c0212e428280890c96135c54b82ef05ba24cc3ee8963006208dc0a18cf9039e24bc4328d1296930ec43668b4902462d2a690cc430395347e4ca8d1d852e2cde0a98b3b967609740158b3716de0aaa68dca2918621ca468ccbbf0a99345e4ff80ee9a2b029466887c3039e206c4978133111a0b640a1828503dd344e16c81ee9a2329d456e8c89152e24e40e8821f05de125c4aa84271a0e075c2b28d0908a61c3c5c98963126619f43b880309a1f1ddc16c82d5125e036c0e78ce519a302943e18cd11035341630e87dd1a0934362c081150856342e33386f49a130f7419282a719e333c42c34d07814a1f0c40d86e112c624cc198867d07f234160188391111a0e240a14d038cce0e44680c581085533fe5bf87dd006133f61b58b350141) (ReplayFast.packedGroup 6 0x34361c88d0c9aaf355c6a18c45174626f44df8507038627fc5668a290eda0b2c60f89c10316334c1d58d11148e33345a889631ab231043818d5a9a232e8c4de89bf1a220ab43be8c45145227046aa8ba3137a26fc68882ad0efa34bc5218a2c9a5f2e8c4de89bf1a220ab40058acd14aa30740ed85830836333c487846f03162a5c1778cd3075635644b1893309ae204436c86b50efa31145148a0f0aba11dc12384b108c2091465682ab18ba0a1c69785251a0a2bec362821315b620fc6538a2d057a2dd434b8b69084e249c38783310cfa26141fc80310bf21ab418282d30e52120c0508bd90c162ce2682c18b152e0bbc66983ab1ab2258c49984d71a5e2bec41f8d0516fd35766918d589ab726940f6827b0aa6049a666ca2919992ce65e5865698bb2b8c5be8c5d057935660eb85651a1226c46ac852506ee1b145c98b389ab30a1c5378a75191232ac49c821f0d8a255401b845317261c3a59ccca716d21c3a6abc0a50f86206c37089631a862e8c4de89bf0a0e070c4ff8acd1452355c5a88ccd8aaa11dc6664d57974626f44df8d11055a1df46228a29138235545d189bd137e3444156877d159a28a46ab80a50f86206c3708963137a157423b8247096211841228cad055628b459c80a50f86206c37089630ef22c4458c8b1b07ae0af441f858d0872261449386970db2204426b87dd0c3a00c41c8888d0712050a59cc2ef1a0e24cc21384d70aee2dd462e8b389aaf283c5218a2c9aab310438181ed024e0f4413d89a517c228b266dc6f30f6a1bb26a1cba3137a26fc28381c313fe28a44e08d4318821c0c0f6853d024e118415683d1048e1df413d855d141e290c5168a7f948e292c0024d518182354e09683429a97134c1fa4d4393fe070c283876d0596184460f8d431a9629345238a2b174626f44df8acd145230740ed8583199e106c487846f1aa6076c2c1841b149a292c5238a31145226fc4de8c1d1746082c2ae847707a2091c5598b5106ae11844b18bb903da32b45dd8c471aa226b4697852515521b140c58cab19ce329c53f8b69067a1c3c16a84850e6a336c3ae841e9aa30a1c537818b19562d2c01b86c49aa7283c47881ed024e15541e88d3316a20d5c21c8963177219c45dd83e71aa634bc2928aa90d8a062c6698cab19ce329c1d58a7f16d20ddc001870f0c02098c25c84850f5a141404382371aa1354e1438a6f15ae2b74570818b06e6074441f8cab152e14dc36282ef1106354c01b4d4b9a96290c5d189bd137e141c0e189ff1a220ab43be8a2c9aa703c430088c309720b74282864b011135465f281429a9f31ec3bb4d138c0212e428280890c960b7426b87dd126600c44b186e1046e03ec0a1820f1a2633e26a0c3f90721351e6698cab19ce329c64e83ab16d20ccc1bb870f15762d9c300833d09720b5407d8735041e0444242841e9a9b30fc6724c9d993a2daa6a5c9bf038626f45148ba30a0e27fc507855d048e11840f68c47195a0e8c156800b08ee12c46a18acd103a1db41658611183e307452a8d4b0ec223046a68cc90d76243c2378d2f0a4a351c55486c5189e062c3fb8ce701c6334c53f819104260cf416a81551a8223da6a3cc3b0d76243c23783a3055a0c9c6a34d4d850e29bc571818b057a32ac62e86c516fa2d2c01b4d4b937a2e8c514850713fe283c1d182ad0976278c60f89af135a0f646a4c41b0b06076a6a3ca29135a34bc2928aa90d8a062c6738cab194e334c53f8b6904260cf438782d50e6a121420f8c35116629a465e4d43974626f44df8507038627fc5668a29014a1f0c40d86e112c6350c5a8855508ee07b44788a0e9a872e8c4de89bf0a0e070c4ff8acd1a85351619d861a9a6f294c5888b1716360f5c3798d37107d2d463bc88c314562d445298ab309ae24cc1778b11162e2c6c1eb86f3107e1ed434b86ed124e20ac3e64b5183821b6411380f116a12ace69984390ce20f9c2588a2b16ae3174694c537167134ce25883cf0b1a1ed459f4d13839e24bc4b68d12959b28a452285a91a5b283c0f6855d0daa11826a1cd430836160c0ed4d4393fe278c0e1881d0a0e307c4df89bd174626bc4d68733168e333c48787c507b23444156800b14aa2e8c4de89bf1452350c5d189bd137e1ccc5a38ccf121e23bc4788c511a59350e0f6853d08c20ab4123877d0aba283c5218a2c967b0f3c2c687b5167934ee13185fc997f2fac65f4d3f91be34fa671cce714fd2e1619d88fa9a0b317429b82bd07ce2c3462d86709a2328a429e83a3199934d662e82bd161a34d46634d2598ba0af459c8b0d1a6b14dc69a83d693ff2cec4ff818b137e070c4de8a29135e27ec3ac894108060ab429e81ed0e0629bc65586c5006e34943b689b1195a34424ffcb3b1a4a26fc0e189bd145226bc4fd87591282100c156853d03da1c0c2d48cad0256141c3b682cb183e30741438d2f014a1f0c40d86e112c61de44ff8a2b14a62d4c68382ef16222c5c58d83d70de620fc62b858d087219c41f3853716ae135c68249ff983a307c165876d0a0e070c4fd8759135e250420182ad02560a1c6978d25135a278c38a890f0f8a0f644df89bd145214f40f687030b5232b42db824709d609c41e885b90bae27fc40e89b1172a29545c28ce30c1a31440774d158946050a671c759137e070c4de8a29135e27ec4a08403055a))) (q (q (ReplayFast.packedGroup 6 0x2a5c1778dcb149e29446e38a5113aa2e6c5148a4114be07b429e82ad0efa28b26e3ca0f0d76157423b890f048e331c237846103da311c05c825f0316334c1d58c6b1b8e14941438ac3158a2b245be8d1309ae35726e3ccd31452084c65e4dcb952e0bbc4ea8b9b1452372c6e3818b19a60eac635860109721414044864b05ba230c6a38525050e2b845ae8c65107e135c29b893307ce258c33886e1087237146998c471b91371e51d818b1b8e2a5c177818b147627545cd8a290aaa07b46238dbd0a4a0a1c56b83731b8a1b844b1893309ae2b7439f8d7d03a136f64a28cd3042636f26e3c4b11b8e12c454b82ef19a60eac635860109721414044864b05ba230c5bb83331aee1c3c6048abb17d231444ea8b9b14522b145638d7318ba10e426b87dd0b1a24cc1eb89630dc203ec6e2820f188e07b420e885b095600c4487842d11de28140128c4d189209d4647874e9b8f0a1c29286c51b8d372e4ea8a291746283c35d890f11de31440774dc98aaa07b26a3c18b0d8a351c6698213128a28a465e4d4796a2258c3708d469b832ddc1998abb19c60cf416a87351956339c66983ab18d618046e084b89a8f32ac5378287135a351a6e3c18b16ee0ccc55d8ce3067a0b5439a8cab19ce34d466983ab18d6180425c8a9705de2d5c26b893312c61b846e0c0fb1b82083a6e2ccd3075631ac30084b901f636ec1074dc395ee2bec2bc4dc19aee1c3c4d68111090a107a6dfcd1b0fee038c1868cc9035936f65148cbc9b772ddc1998d770e1e30242968b4715762fa439984ab1b762b0c5628ac71afe182449082d5125e0f2c345843710261fa26ddcb7706662aec6bb870f135a0a1c29286c519ce32ac6718111067a0b5439a8485083d36e65618ac50d49368e6d18d7e9b0b121420f4cc796860f9c1c28537124e331c41f8d85057936de6208344967f09145998c57167d36464198109087a0b54497899d09c2034c332859715c9363e62880a50f8616043a3820f0956206c44681431b2a0a1460c83f31b1e36426dac5c71a7d36ce6288167140936c65158b3b066218741fc84d705de34dc5ab4daf945602943e1881b0dc2258c5ab84d712662a5c1774dad988226926d5ca2d14aa187c2a981a69b53121c3944d8d8cce1bd408a828715862b145638d7f1b1a10da6d3c5ed0e8e199c2c086f5072204545c382869b4b2be46d1cc390e152b365f4883b112e05dc56686a49b432df426b4d9f814a1f0c40d86e112c62a5c177893309ae28ec5ab4d0d9a1a0a1a6cecc530dd1355605287c30e8e16041c883f910ca34740184b6f8b021d1c1074b35966a17e45998b6f07ae0af45878d54993f327c41f4d9b8fee1cb426d4d9981420f5c59985f89a530e144938671130a0f9c6944d97989221243ad86f2997f2b5465f82bd182e0dac1eb8b330555363e6c78cbe9a7f304c3328cbe956b0bbc05287c3156a12ac10787470b020e441fc833114762cea55aca3b014a1f0c40d86e112c60bbc49984d717362754514855503da311c3f5894514262ad468f81f30e8e1604251839102860fe41428331166e0dcc60d8d3f197e31345024ab5841e2ad465a8391111a050c1428d9507e602c46bf8ac718a2365c1428c1b1a7e32fc6268a049b2f0dcc39f8d7d1b2e0aac5998b6f1b220f5a6cbcd9715b607426cbc2bd06d60f9c29b883f15b207426cac0a50f86206c4468143050a186c391851d03de33442908d4c9b232c3c14280b10482281462689610eee0b6416a892f0ee6036c4ce81cf1b222b926c9c0b11a8a07ba65ac3f906622cdc69783730556171c59983d7182e32fc62687c114092ad637089631266135c4088a290aee31645be8883084e1cfc2b2833106e60fe45f585c7072222340a18d8118360ccc64e8cf310ee2da43878c9706de073c28e82d5125e0fcc3b982d9016207bc6bf869102222a1c55a8be3196a2eec2a687289b2313546bf8cf9150e2a4461f8ce517c60f5416188249b1f31345024d8d98f618226c5c0a50f86206c4468cd10286147414283f3016235fa647cc8f0795362615c804a9b0f31440774d85930a2c546c1c4390de61ed41e74b4389620914155867106d610e415e83cf0b1a1ed45a14d2f884e2cdc2bb837315a62b5469749ff9a6a15dc21383310c3a0fe426b82ef102227fc36c4d8189562fa455d81d1107605dc44b804b1aa2065a6b4c28506e62bfc60d8d689aff115455b811e96a71dc40184a7f988229fa665c4f3199533260c88cc89a3b347400e4b6b847e2daa59dcb3b16a5347e68f8264966f2cdc2ed4d7d9676125a5c1cb3b1705317e59d8c5e9af7213c4804d798cfa1dc40184d7783ae159468489b116d2114c65386c50a4a0a1c53a8ca919112cf62588b3c99b7336c4154c65945631925aecb3b14562d726bac927130a0af26b9cad715c22b8c1b9883f057a03c44c286d9124e1a5a5bbc1d70aca106419b87130f060e6c2548c9d19e60a9c36285330a4a0a1c6448c6716ed35c600184570d1135be1438d6d8a4a1b126b5cb03160e0bb26b4c021197d359e6078b01183220cc64b82b11acb0cec28e4d638f5a358622b80029abf0e5c3944d158dea199c21583891a29341641d804a9a5f0af46aac83f06d6327a666cd4d19a134461c780ee959b0fd466088d093ff2c4458c8b1b07ae0af441f858d0d2e10e46a1c985124d) (ReplayFast.packedGroup 6 0xa1c5f18525090a1b1420f80e31992371449587031b821b844468963028624cc5f28d79010d37163b68d770e1e121462380ff14b212c469a8577084e27fc1658b770666302454b82ef183a278c32c838f1b8a1b844b186ad126619f4018884f120208d43d1830517de31242418dc711621d6a6e5ca290596062c3b68c1d19a636cc3948daf0c2227545cd8dcb03162ddc1998d770e1e302455d8be90fd20cf416a81551b86267405387350962334c1d58c6b152e0bbc6238d470316334c6d982870a4a1b146c7818b19a636cc5148cbc9b9707b429e82ad0016295407f8cbc96c312c45598c5c9a27334c6d982cb0eda075c2b28611183a27545cd8a291b7607b442d890f08de34fa6ddccd3075631ac30084b9152e0bbc26b893312c61b8407d820f188e344c6dd4ccf984227545cd8a29174626bc3998b470a5a333c5b08403055a193429e8dca999f14b46108a29199e243c4b2888f037a13fc6964d918dc2135c6914c6598ca0af44c281d1124e2fb634b82269b83180425c80fb0222083a6c2c60109722d44699896308721b8433880fb07ce083c29b8c6517c604446c24d4795862b145648c5d09ae24cc4b186e11b8a344e4958d129b5f062c6698db31aae27545cd8a291746155423b89451b0e07b45a387331b5e297c507810b197936be6ab8c2113aa1adc447894508ee1554165818b0eda30746d786c50a4a0a1c0eb85651912087c5c484350dca25ac2a880cb16ee0ccc6a382431a7d351e5bb83331aee1c3c6048abb17d21fa4345892f12422e6c4ea8a2903da2e8c5638ac3188e30f465e810b141e006c6bf4daf831632ac1e38b9b05d22e8c5148daf149a291c5dc8b3f146228ac60e82cb0eda062c5bb83331576338c00182630f5a1a2c497843d067a0b542ad80a702aa2a5c4a28dbf1956339c4ea855503da311c23b8d770e1e30241778dc31a8e042c5078a131b821b844b1893309ae2d5c69485f90fee038c2428cc90e520da45e58dc7035a02845f68bef17e214a40828087163a21a44194d4783163074165876d195629bc14385251a8d343e37080fa9b67075c43b82131956149453782869a7f28a43fb872d0fca06b468ccd190e51346e68d87f70e5a0c343f281ac9a271c0c6ac8d129b5f062c65583c7183a0b2c3b6818b16ee0ccc55d8ce3067a0b544ce80a702aa1cd44a28dbf19ce35dc3878c091b86363c4a28dae9b1f062c6558a6f135a1fdc07184851992107c39480ff06d229540d68dc7034e14a458483d115e2187c5728a2f14593256156800b14a9337e40884d69b5f28a465e4d1986d234626e3c7630359361e2968c2114521adc2aa8dcb911e06f40f64c738a5a31ca60fc10b141d355e6ab852d168e1ccc4508759096a1d840e1881d0a0e307c3b682cb0c2230744ea8b9b14522e8c6e58d570a5a2d1c39988a1096a1d840e1881d0a0e307c3b682cb0c22270460e89d5173628a46c38dc714a2290452f81ed0a7a0ab43be8a2c9b8f284c6e3818b167e02943e18db1072216043a3820f0856199c25586f51036223437086ad1736291c5d18a29149a258c5a882e917722eec4ea855503da1fac46985bd04ee28ac5298a4b149228c46d78d3705de24cc26b8b5d1a520a1c21c81150aca1fdc39684db080204bc02c8587054e17e466f8c451b6e0c946848c51135e26b40a1814110ae28143878c4d16d2114c67986f906662d3c5f48abb04ea10841a1885f1176044464a4cdf814a1f0c40d86e112c60bbc49984d70b021d1c10784ab111a311c66f82cf028636546c7828507e60f5c3d280b1048216343488c5715562ac437987db1a7e160405287c30e8e083c2558d9507e6090440d888d02860a146258c511b6625f45028c49189a20944b085211a1d34fe0508d3f06e61cfc028891d1afa15e44128af303a1337e05287c310361b844b182ef12662cec33e8bbb188e00c466f8c570b1a0f5c5878c0f1b1e31041a28db3014230441168d9099bf02943e185810e8e083c2558c470de62c543ed884919be31041a28db301420a6c02b839905aa0f2c4ce8825107636d45724cdf814a1f0c2c08747041e1bcc42487db18a212ac62389e30656365433a898907e60ab448782410f2a25e450288250ad2337c61a852102ce1d542414dc78316371c4ea8b9b145215544a288d303da2ad405287c31036367c67482ef147635745ac8c5e9abb1b844b18933188a2cec198867d07f20e44356888d1aba28a43b8870f16d2329c43b8d5e9abb00c416781430afe120c4be80e71b552ad654b82ef17362754514855503da2ad41678d5d1aaa12ac1074d5d9476284c3f582ef1aba02943e187470b0232d41c84d5d841e2e6c4ea8a290aaa07b455a82cf014a1f0c40d86e112c624cc26b8c47196a1ab46ae8c511b92171c1b98b370e7e19f46be80311b2e31345024d979a6a315c4d587eb140a28b40e8877d0c3e135441d82ad07a2012c33181a70eee337c52a82d5079620941bf8d970c16120a6e4c2ef12663724177893309ae32fc6268a04997f25843bb82d905aa24bc1e589211afe2be441f853707ce32fc1b9873f1afa074426a883b023620926e4c031167619f26aecb5709ad371e51d80a5096234d43e1881b0dc2258c54b82ef12662d5c26b4d8793aa2e8c51485071aae14b45a387330eb2283c35d890f11de12d440e8d869b97)) (q (ReplayFast.packedGroup 6 0x32660188865193225a2632cbe510ae17aa674cce9149e294437982bd18ae34de1b58245055533a669b8ce89a87204444186d903a22b6456d883f057a350c34b4c6b884e35f40e84d11947e3442559cd29107e14dc1f38b5304ee2acc5a14b5394fe269459a8bdb01412dde5ef89a49b6730844ea8895195a223c42d855f12c9334e59e80ff197936be6d783b50316334c6d987289b5f289c0c58daf16ee29ac5398b529b5f29b453a8b539ade32aa5bbc18b135a0b2c5bb833316a6162c42f842116da10d4372896b0aa2032c67386c50a4a0a1c1218daf152e0bbc66983ab18d6180425c85050112192c16e88c318ca10e4570883f1aae333c6d9876d1aee1c3c0eb85650c2230744ea8b9b14521fdc39687e5035a2d844a28d3e96c334cc5a183e716c214dc5be8d5903da216c487846f1a7d356666983ab18d62a5c17784d71266258c62380b904be35645a54b618c0212e428280890c960b744618c65096210e42c68ac7158a2b0c3088c1d16c21f741eb8d13187a040c4858031083a1dc46c98d7e9a27355c6894b5396a636fc165818b16ee0ccc3b68d770e1e302455d8c1d17d21fa419e82d50ee60f1c5f14dbf96a636fa68dc439079e16343da8b4098cb2b8441f8ae315ba070433883e70a6e31925a9cd57199e062c1658b7706661db46bb870f18122aec60e8be90fd21a2c49789211b5e27545cd8b53158e2b0c6108a290d6e155444781ed187a040c6238d7e96a72d4c5ae8b7d16c2293c6634b538316322410f8b89086a1b944b5855101962b1456182cb16ee0ccc3b68d770e1e302455d8c1d17d21fa41a188bb0182000c13187ad067a0b540538daf152e0bbc66983ab18d6180425c85050112192c16e8d570c2230844ea87dd16a6334c1d58c6b152e0bbc26b893312c6180425c85050112192c16e87dd1b6635dc38781d70aca27545cd8a2912ca0e4c487824710b60b840f68d1b1a7e30bc3c987631b962fbc0188087059e35625a9c88f187a242c5a981ee9b7f355c66782870a4a1b14165818b16ee0ccc3b68d770e1e302455d8c1d17d21fa419e82d50ee62f8c00182630f5a1a2c49786c1095e267405381550e6a36bc6698db3075631ac30084b90a0a2a5c1778c2113aa2e6c51489ad0fee038c2428cc9083e36fc23782e1128a243c123885b072607b4447890b1656097c5278a51198e15dc2138d791b812cae177860109721414044864b05ba12c4242800304c61eb415c8dcb00621f745598d3516fd36fe6048abb17d228a46df8dc31a32371c0d68bef17e22c24294808718a62bc448a8ae5145e008430b80f700d205ac5568b2a9a27333c61089d51452223c1c9824705c234626e0c93312c608dc6ac814317ca021a6e5c84f0ee22402595cb2b0af136be0c582cb16ee0ccc6ab89ad1b5e372c5278a51198e333c6e0850119ce225c2c582430d8a217c292842116fe0a1c5b68ac3158a2b2421a86e512d6154468980ca9b8336bc6e58a51149e331c54b82ef0316334c1d58c6b0c0212e41658b7706661db46bb870f18122aec5f48c1d0fd20cf416a87731b820f1c5f18b7d09ae24cc4b186e101f616141074dc18596062c5bb83330eda35dc3878c09157630745f487e9067a0b542ad83cb1aae372c6678daf14a2293c6638a5719a60eac635860109722a5c1778611184227545cd8a291b822b0c5628ac715922b845718b7d1b76135c0f6893310b6258c48786e112ca03ec447820f187a1d3c21b8b2f163937060c58b77066635dc3878c0915762fa43f4800304c61eb419e82d50ab6029c0aa87350ee629445278cc70aee109c258824519a636cc1d58c6b152e27545cd89ad050e2f8c29286c505de28a43fb80e3090a332420f8dc10dc2258c49984d710221b646bc81ed10b6243c23786b51b7e295c5288dc3107e1ca434b89271a32371c0d68bef161214a404382bd163a314c6228985020a17e40508bd7167135e633e80b9006235e46bd4dcb9b5e062c1658b770666355c4d68ccf1b961404673858b04861b1442f852508420a1c5b68ac3158a2b2421a86e512d615440658b611a25372e6ab8ccf1b5e2a5c177818b19a60eac635860109720b2c5bb83330eda35dc3878c0915762fa460e87e9067a0b543b98dcb09620f1c2c28be3041e03ec370896312662d4462e84d69b970b2c0c58b7706661db46bb870f18122aec60e8be90fd20cf416a83cb0e6a1dcc6d784b1152e0bbc66983ab18d6180425c85050112192c16e88c3135a372c3a08aa71a8e2b145638ae10a2220fc1078d8501f631746c84d478eda062c6bb870f183a2a5c55182cb16ee0ccc6048abb17d21fa400182630f5a2a7411a8be51202334c6d9833d05aa1cd43b98daf09620eac63582ef13aa2e6c51489ad050e2f8c292841f0d8a37046df86e108de258c487893316a2216c4ff8d3503da0e442bb888d084e050c33e82cf0ee200c26e5c2cb03162ddc199876d1aee1c3c6048abb183a2fa43f4833d05aa05546e1883f0006098c3d680a705fe1cd43b98daf0962334c6d98a9705de0eac635860109721414044864b05ba230c6ab8611184227545cd8a29135a1fdc3948d851b9604ac23782e1055a243c123800b056a216c1c98a5503da223c6238d47096234d42bb842713fe0e44165818b16ee0ccc3b68d770e1e302466983ab18d62a5c1778c1d135a) (ReplayFast.packedGroup 6 0x370406088bb06862dd43f44a5d80621dc46718d8d04be297452f8c1f154e21dc14381150dea199c215858109460e440a183f9050a0cc46928b3704ea35a462680210fbd36365cd89d51aae36bc05287c310361b844b18cc71b0e2aec5f48c210d6e223c61e81db199e28a42aa81ed188e0ba469482cb0c2230745d18d8d1456291c5268db1167e2d745dc83910bf20a1c2c0842b0e8e199c37a811510ee1ca45e580a1103209d41a188bb01822cac1b9873f1afa07446828dbe9b1b2aec5f48c3d0f86206c3708963198e1fac4a282ef1a3e07cc0b08a291a6a315c5af86f316a221dc62f8b831b4e14dc1f38c5d161a314404a838f041e36543f482750a02204c62680211b1a10ac2c0873b072228ec1fc8373166e0cc26cac33d0d160d0c16a892f1176267449080c1165634145728ac3158e35fa671ccab19c6000c13187ad1b292d7e5858b13162a0f5c5af82bc96a32d443944cdd8dc2258c17789330cfa32e459d8d7b17362754514855503da311c4d686171a82097c59a80a117b6337443b8cab19ce338c535833d0d160b544978735117e24841e38485083e03dc0888da51afd33764a282e9173628a45d189b10e5234645e5854d177203fc5d38a550c82069c2a9869e9a972ce46d780a50f86206c370896305de24cc2bb8c59084e0cc433e83f9072216043a38d4b188e2c645ab8d43087236bc05287c310360bbc2bb842706620fe41c8888d16721b844b189330cfa00c462c818b1aae1db41658611183a30844ea8b9b10ca33742d4870303b606f40a182851a4a32b46678d87111e12c459e86af0b1a226c1eb82231ace22146884cdd967236bc05287c310361b844b182ef126615dc213867d0062219458c8b571a8610e41e7833107f20e442c08747111a1dc462c85650316355c3b682cb0c2230744ea89e3135a14b45a3873319ba14b45a3873314322ce46d780a50f86206c370896305de24cc2bb84270cfa00c458c833107f20e442c087470ee231642b2818b1aae1db41658611183a30844ea8a2913c626b435b8945111e35dc408888316960d0c45d80c11b8135de1998c9d10ee346404a820f1aee1cb43fb4cdd8f6a337450c8811110630845148d1316960d0c45d80c11b8225845bf888f050a36241c981431956091c12f887705c2334c3944cdd8666327443b8cdd149e1bcc3fb872d09b610040978059112210d45b6842110be213c1e384851af201442278d5a9a972c645cd89d5145207b442d890f08de259401887710aca355c1658611183a30846a58333193a21dc3948a23199e223c68c803103161db460e89e3135a1fdc3968d77012a083a6cac4851b95352e6108d4b144e223a6a5c81111062d2c0ce8d4b1b81319636a82e0995b2844511872910ee338a66ec7290962163450c80310ee2062c6ab876d183a30844ea8a29135a2cf41eb80ff0fee1cb426d8401197a04bc23782e100b2243c123889110b60e4c21a888f09862db404a8b650842083c64cc85f109e121408d8dcb19ba32625a8c0ff197935de5b5896b0aa2032c26d87e5080206b40978059112210d45b6842110be213c18683c7090a046c6e58d5b8f46222c1af82fe96af28ac5ab4c1f928a11dc52f8c1f19792d2e55d8b4a96730bbc58c8daf014a1f0c40d86e112c6355c61089d516720bbc58c8daf014a1f0c40d86e112c627044ea8b9b1ab635dc6634d5b90ae1b844b18a290aee109c19883f9072222346ad8143059e07b42aa84b116a209142fc8d4296732ce466386b70aaa32b42968b470e66286432c888e9673355c4ea8b9b14522ce46d780a50aee109c19883f907221f0c40d888d16321b844b1876d183a311c05c82cf02862f94632892b0a5a2d1c3998a19059e311c6d78d570eda184460e8c2113aa1adc4478c3d12163652632c4b116a2350c21c858d07ae306464b81cf125e057c6328a99010d2ce60f6885b121e259459c8a271b6536166b58ae49a83215c3b881430062223468e8d409a8f0a1463289611a721eb2553cac715922e1c1c88d8a98bb317c1eb8b3305560dac62e8287022a1bd4333842b0b020e441fc8db1066234bc2134c5d95c62d7415e4d7b9a3a19f41fc8d0d1973109c6be8cb8967330842968b470e66286432c888e9b2b02943e1881b0aee2df4213833107f20e442c0888d0e8e050c107828510ae36541f980b11afe2a1c6dd896103de2ba45bf4dbb97ca1ddc16c893105aa24bc131877301b6073c3d68cf9010e2a4461f8be3129e3392692c85717ca0cf4345800306860b5449782631176036c0e787ad018233e404381ef187e05d46724cc789622d446638a4f1a49370661e81d11a0a02541074b2b8042171c4b04d0582ee34126dfc095041d2dd644b81d0967728ac59d4d2f96ea34ba6c9c68b125e1b0419e82d50ab62fa41b98ad315aa008457f85c7163a305c0344d1382ee2dfa5a5cb67112e2dfa6acccc7149e34d2674cc21145202e40f6885b121e259432c888e9ab728a4622861710ae02840a18bdb059e356a58ccdaf014a1f0c40d86e112c6135c4998a9705dd36260bb8d8896372c6c41f8b190a6e33a41f34b5194a22d42693c4011a4e0cca69fc83f0a6e0f9c67482ef07f20e442c0842b0cce1bd408a8877076a1ca25b0c35f014d33a658b8ce89aef155435b8d5718422754656852d168e1ccc50c8659111d)))) (q (q (q (ReplayFast.packedGroup 6 0xb2c5d18c1f0c2236bc1778c3d154e0a1c68f81f302c202943e1881b0dc2258c499876d16321c3c1658c1d1a32369c6bd81150062347c0f986f51a2a199c215858107220fe419884271afa360404a820e983f0ccc6798487183d33a66d780a50f86206c3708963126615dc213867d09ae204456682cb0eda2c643878b69031631642b28cf306660cc41fc83910b021d1c3088ce90062344c5f488831aae333c4e08c1d184227545cd8abb04ea0d0c45d80c11b822da40c5856519e60ccc1c9824705c234643fb4dc1911e1fdc6e08d19188a0e24683846f04be2f7c487871f13492a9e65c8d07154d33a65668d5713aa2e6c6744acd952e2b3265bc16312112b365148daf014a1f0c40d86e112c60bbc49984d7159a331c4a287f71aae333c3b68b190e1e2da40c582cb196e2d5c5cd89d51aae36bc05287c310361b844b182ef1266135c5668cc7145215540f68c4718421adc4478c3d04ee25143fb8d1f03e60584667818b0eda2c643878b69194e0b2c4e08c1d135e26b45f48abb1a32317c5c18da71af614dc5c8803107ce363462e838916162c346078b01012a083c6a18d3518ae1bcc5a884871a121cb422984db080204bc02c8587054e0c9437c8b45169e161408d89550842087c42f8c890b1604443f4833d0d1626a416a892f07e61cd41e5899d0a361b040fd841f0e9e209454c866109aa0c4455c8ae5163e06ec5178c92996f0ccc679856518be14dc5c883e7028a121c62e85cb066e1c4c3c1839b09520a9c19283dd0df22d142298955043e322414381150dea199c2158581072236c465b4d43988a291c5258b3b068a341a68ccabb17d2062c5b4891f098610d4372896b0aa2032c6538a29135e26b42b288771a121cb468c845309b61f9420081ad025e090c02c87e90b0e0cf434582a705aa24bc192873502aa029c4ce86c10df22d145a7830d12aa108410f885f19120f1c1ba8dc3083e1d8c15c8bf116122b9451780210b8e2bfc0344b5793aa355c6d780a50f86206c370896305de24cc26b8acd198e308435b8659111d2b36165876d16321c3c5b4818b05de31642b28cf3066630745f48daf014a1f0c40d86e112c624cc26b86110aee109c19883f9072216046898abb04ea0d0c45d80c10cfa2b340188747194e21dc5ab8d4308721cfc40888831aae333c4e08c2113aa28a45d18cbd111e2cf46ab8c2113aa30741658daf014a1f0c40d86e112c6333c177893309ae2d5c6a1843903161db458c870f16d2329c62c88770aca33cc19986110aee109c19883f90722160455d867d159a00c44328cbd111e106c2c181db17d2344c13a834311760304345892f12420cf416a88bf02aa1cd43b987471022220c5be891f098610d4372896b0aa2032c5cd8a29135a15544a281ed1a32311c6e087f70e5a1f940d6824315262a541868be3078e0dd46e1841f01ee04446d14b3d89622cf41228dc114b22d442fc845d1a0e364c23780a1145e2f8451d883d121e19fc3ef4cbd94520e4c35b8247167a0b845a84acd9b5e02943e1881b0dc2258c177893309ae1db458c870f16d2062c62c8ca710ee1ca45ab8d430872355c6678c2113aa28a45668b3d01fe32f41708247072619644474acd9aae36bc05282ef0aee109c19883f90722160430887c30e8e206c44682cb0eda2c643878b69031631642b28cf306661b844b1893309ae20444418c1d184227545cd8a290d6e155444781ed187a242c167820f028636040a08acd16fd2c6654b8a27173627545148daf014a1f0c40d86e112c62c646a58cc70aaa07b462387eb08ee1adc3fb8b3905de347c0f981610546008c2cc818b1aae1db41658611183a30845d189ad199e361c44781db187a29741998c9d19ba00c43b88dc704be297c60f8aa7141e21dc14382b317061d7c08a84870dea1cb433384db08561004251812f028601645f28285112210d45b6842110be2a5442784851b7624046a381ef1116057c6268ae905aa24bc39d899d039e1f046c24dc796723074165876d1b5e02943e1881b0316352c58c86e112c6331c6ab8ccf1736275461086b7111e30f452e833319ba00c464e8a290aaa07b462389450fee0bbc68f81f302c2371c43b8c5f1b4e14dc1f38c5d19322e442434c9980621dc40c5876d183a27544d6872d09b6100404a812f041e0164448843509862db45b284211931371e69484390fee28a44d68dc70e5a159462f853707ce317465b8db116ba34325c8c2ef1a3e07cc0b082a3004616644218b910dea2e1c6814cb7961634d462b8b510de5371e5148d190e521dc45b5896b0aa2032c4f184db0fca10040d6812f00b2224421a8b6d0842217c42783c7090a0c3418989011116128416a83f30e6a0bfc05384af03f6107c3d18dc70a52129c15c875d089e2c24629816b197a08b407f8cb699bb32745cd89d5145215540f689450dc2258c1778933174619f46bd8b3b10ee307c69a8b5f18ae2d443794a5d973627546ab8daf014a1f0c40d86e112c62c646a58cc71b0e308435b888f187a076c6678a290aaa07b4623819916720bbc68f81f303161db41658611138230745d18be9157629745cd89d51aae36bc05287c310361b844b18b191a96331c6c38abb17d2308435b888f187a076c6678d2916720bbc499818b0eda0b2c3088c1d1a3a19f41fc8427072235f42c0874719ba) (ReplayFast.packedGroup 6 0x2d02575cccb0fed345622b834c9a0f31b43f44b838f362d9a5a6ca29142e2f2c5a64cc788122fe44674c5996f224a40fb4ccf97d21fa46368b7298d732e46378b7298bf309c4e382b69af72aec610863908ea2a242fa8c37197231bc0c74aa798822b245618cf912d234f669e81ce959b2a5c56686d3183a2704165876d1b5e062c61483b513e22a9c6bd8031014a317c6358c5f159a1b4c60e89c10c220b2c3b68daf031630a41da890313e2022c5538d7b00620bbc05287c310361b844b1893309ae2e6c6678c59198e09dc3f5886515762e0c5f48d1f03e6295c68383f3027234545f48ac3158a07bc06088bb15d60d0c13a4d15850e045437a86670856160425183910a8a0fe41988427166e35f468a8b1315d609d419e834305aa22ec4ce80c112c2012c595828506e62b940a18b7717ba110c00284070905333e56686d3183a2704165876d1b5e062c61483b513e22a9c6bd86d30062333c43b8ca716d21c3c55d8ce298d70ccc3e1881b0dc2258c177893309ae31ac663868d135a1fdc64e8b9105de347c0f98a5714521ca42438cf30e5a2da426d870f080204bc02c8891086a2db45c48421043e217c2428c8912020a1c0af8115125e1bd40e786670856128c51e83a5177a2f7c64b81429a5321dc3944c9789f2325a64ecc9d10ee1ca262ec2450bf131ae64e82ef18b221dc3944aeb989a140c51e84fc9a0f2fa44d48275189a140c51e84fc98bf2b343698c1d13820b2c3b68daf031630a41da89f1154e35ec01882ef17360e2462f8c45014a1f0c40d86e112c624cc26b8d1f03e63164663827716ee341a62fc18b0eda2b343698c1d13820b2c6d78c29076a27c45538d7b00621dc43878b69194e21dc6674d7b814a1f0c40d86e112c60bbc49984d7173619f46bd84270aee331c13b8c5f15d631ac1998c9d10ee1ca2635caaf0e5221dc6558ca716d21c3c24289010f5a098c0018c6b1a8305dc3d988d095d71ca443b8cab194e2bac5b480030e1e098c24287ad1201317e62f8c451a82215c5bb4c5f8e1e2da465388770e51369e2138d7d15b2074268acb1d15b60742553ca97159a1b4c4f883b5185236bc05287c310361b844b1876d0596270460e8b9b05de24cc26b8aa71af62e440188d150e52121c6d38c590fee1cb426d8401025e016462f853707ce31746948b831a3e07cc0c58b9b135a10744328abb066633cc4488b69086a1c3c5b68b890842087c42f8c89090a0a1c480811502be128437a892f07e6199c0e781fb0856129c4b48581094608b458f85310722151464b84831b62050c59a8ab29b4f36bc05287c310361b844b182ef1266135c5538c5f17222b341da8729090e2e6c4e0861113e21b4c68f81f302c2345462c853707ce317466387eb0e3611dc6bd80311b4e2e0c04589031852062c6ab876d059630744ea8a29174631e43088daf05de347c0f98161154e2b3436980a50f86206c3708963126635ec018886509ae316462f853707ce317458087f717220ed439484870e5a136c200812f00b22e6c4e089f11a2a303c5868cc70fd61c6c20584771b4e2e0c04589031852062c6ab876d059630744ea8a29174626bc6718d3f086a22441998be91b2a31445a3841b0a5a28fc507849313f6250461c85b7119a091c44d84eb05b61aa46c983f31352186c1a58275165631340bb842515ca01345ae8a5498f31c3c5b48cf30666365463c88651602303c5868be9147e283c4fd8d9307e626a430d834b04ea2cac0bb8b189b2728fc6288be910ca20bc55c895709fa313413a8d5112c134fe6d782ef1a3e07cc5538acd0da602943e1881b0dc2258c4998d7b0062219426b8c5918be14dc1f38c5d083a2e6c4e089f11a2a2c346948b8318521db460e89ad16da2e24210821f10be12146448901050e057c2508115125e0fcc37a81cf03f6199c69f84a712d210ac198822d163e14c42c084a31676325c2a28143166a120c559cab3096602826cac41d161a2c2c6ca839903f60b541f9899d1352186c5f48275004205dc5728ac3158a21940f74d9598a221944b48c491b2a31340bb84fd1476307c6c94d9597d2160c0ed873304ea0d0c6ca88bb041e030435383e3186a012a60fc1d11afa1cfa58ccae519732b0c56281ee9a2b02943e1881b0dc2258c4998d7b006231645c184d71a3e07cc622845d07122acc683cd071a2a32e408a828696a7303c20e8b0110652bae64e833317d2329c5b4870f04ea2d9c5758c6a99d30b544ce8ae4954f0b2c56683b5154e36bc05287c310361b844b182ef1266135c60e89c105961db40c58acd19d2331c13b86d313e20ed46148b9b16a62aec60e82cb0eda062c56683b50e5221dc6538b6919c61c3a5a9c0310cfa109c55d8d7d17d207440bb82750006098c3d6872910ee32ac6538b690e1e12145a98900954f0ccc64e88770e51364e5f48d9306e6008413a4b538dc2258c49984d71a52311442b861716a63502674c0a50f86206c370896305de24cc1da8577084e19f467486d30062333c43b8ca716d21c3c55d8ce299d30ccc64e88770e51333e1da8728959b289c54b8acd1aae333c6d780a50f86206c370896305de24cc26b8ce9198e1fdc1778d1f03e6058415180230b3236bc6ab8c2113aa1adc4478c3d173628a42aa81ed188e02e42d4825f154e0a1c3af89450eda2c643878b690316)) (q (ReplayFast.packedGroup 6 0x3a062a980929cff154c1254e7d8aa6200266ec12d01ea337258ec12d0f162c7273dc12d122e044a572c12d09de2b9255cc12d08762ae273cc12d0c2939de09689a69ceb04b42cd4e7388ae06c457249b988ae23a44dc4be388ae1c245f14e7188ae1f5a737c457060139b622b83e09cd70cec1194e6986761c8a733c0c9100a2ee2732c0c90276283a4f4c0c90f5227a26c3c0c905ae361a731c0c91275398606486269cbf24144378a0e9963241423f8cb09cbb24141114e5b920a188a647c4ed0d2a323a72cc4ed030e2f8a72bc4ed0ea5395627688a89ca70d7c2ad8b1c9ca30d7c22381129c9f0d7c17f8c8e9c9b0d7c39a89b89c970d7c2574e4986be06fa723c35f01b539161af88be993317fc15a8c989c8717fc3be8a2c9c8317fc11889e89c7f17fc38b4e3d8abe00645dc4e3b8abe08346584e398abe216c6c34e378e1e09541634e358e1e0f742294e338e1e247c5b44b19927218841c0814c966b24e43108b19166938c63ab886d163938be3ab801115c930063ab88e3180138b63ab851b157138ae3ab861917c538a63ab87989c4f1d5c2094e2593563262711c78f196138864388cb09c3f04fc6584e1d8d1a32c252ac0dd14a9386e0d38a549c3313ac52a4e1787fa28b270ac2e91771384e1058a0e9c230e8c5074e0f88ee283a706c7751b0d382e29e8d869c1315546c34e0782b627a2702c49b13d1380e09c8b1c9c030bac58e4dff88f62c726fec0a3022537ee3fd8ae49bf3256c6474df780de26e26fac5af17c537ce3e689269be307044614def8f8602926f6c7ff09b537ae1ee811c96d725ac5b54de7891a379a6f4c87d1bcf0ecc5984de59842186c1f9801308b21362635cc3718d5310661b859718aa0b64270804b15e2233a642cc21190931666168c5896af312c5ab4aa798962a9a6e5cc271b9531fe6108c7e9b1b31546c64ce398a2338a5bbcc4116ed378e62080049bc3312c1884c3b987610da6efcc3b0e9d377661084d89bb730844644dd9984216ca6ebcc210fc5375662685e89ba72eec0564dd1988a15ea6e7cc45045537366228156991f27ac3d14d7398521322617cc2f108936f661781d8997f30bc2944d9798aa12b26e4cc4108f932d662a87189aab31043c64d5f988204f25accc4105d9357662586509b3f312c3d74ab5984e0f026dacc27010d34b662584a69b1f312c4b44dc5986e0e326c8cc3712c136ce61b81ee9ab730dc0254d79984e17aa669cc370a7d26e64dc841e9b1331544b74b4b985e086a6bbcc550b75344662a80d29acf312c4be4cad984e0ada6d2cc4b06c9339e620819e9b7f31440774d0598a213f259fcc4b0cd135a662580249a4b314439d4b75945e1f7a681cc21111d326652c875a9b0b2fac0344ae9986e1a926ddcc1d0995371e610818e99bb29644bb4a5d97a601526c3ca2903d931e66168c789b7330dc6dc4cb9986e32e25b3cc2d16cd35ae6208d6a99f3310467c4cc798aa331a59ccc27183d2f9e5458be699632f546584a0598a228125c1cabf170527fe6d889fe9a9734241ca4c5993f22f3462c4b7f88b230845638ac30bea321269dc143111a206a5a9ca57158e2b0c6418b531a760f82697cbe51a5d368e6178762994730bc2244c8d97d230b410e8c8c998b120c40d86ad0dc126ce5f1835f0ee52cd62e9828f08422cd44d989af19892cd66518b34996f1c4c3c1839b196d2cce0b08b3b83e6347e68f80c506622cec1558b3305dd332e66587f6967b0cc41fc4cbd8c96324e0448b638a0a2bae25c86011adb35b41d58aea96fb05145c8cb9116362df26b6c0370d8a0ddc6b64cab99561b142928a75050d2db60c58a6d16d932ae0c58a6d195535b65a08286968719c45a1843894e729cc6b68b6294e729cc1434c67831629ac5b6cb35086a2db25b1c18b14d632aa598cb63166136c65288db0993b2d3c64e8532969f2d3c63389bb135e2d125a7c9b71a1224e25a2c96716e134266848b4501aa22241a04b45968a1fb43df80d4968b000445283409a1334245a280010b2a0d025a2c7ed063a0352684c0d502ba0d025a8cc5504e52d56644821f14ea29cc31d895510fa2d5449c4d4394de2cd45b68435031536365ed829909592d5e39c8895004934be6208ac91586049460a878c9b4f1d342c58d069677109c59d8da71a5e20fa683cc2d17d2308468387e29b83172c19b4b6596ca09aa689ca83150a15e26c0cc27046934665e980ff142e07e2632ca1717a60e3c39d81f918ca0eda664c0e31991339661f87f319c9307e36f8bf712012c664aa856e96bb243c35d8a0e9b27218c23982ad07a208c43bf81f900aa27d44f789e8968f154c2394d95909e1e4c1e04d3f8dc2206a63cc9f903fd33f667e82bc998702943708cc295672c5c4dc8287031632ac3628525014a1f0c40d86e112c624cc1774b83985a2e0a64ec9e7193a0404372896b0aa2032c46580e30fed2df62bb8427066203140f981610546008c2cc88430ebe1bd4143866716fa10ac26b85810c3a0e4259ac0ed0842202442f89ad1661325e5158d351a672d7c6304b439a662d0a5c4c525042533b6676858699e730dc4b08a7b0a7d327619286f904d5338e51e80ee994f2b1c5618b010ba21daa595c56503ae02943e1881b0dc2258c49982ee98af075c2b24b4194de32ac0c54b33962e2c441228b3318ae) (ReplayFast.packedGroup 6 0x1fc6498b81010234e47ae8c4d1eb637bc0eb85651a8625147bc86391eed3de65628ac308ea36ca7adc4b118ba366c7ad8f7919da349c1708f07143a3a1c4f289e718b13e1e22c8f3e9f0b0fb47c1cbdf1c393e065cb89d91c113dfe5228e1c9efb214449481f69ef72eb47044f799a863d6c7bbceaf143a366c6934f659b423d940eb8def1a7e2a5c6914d8b88ea362a7bacf6f1a6d3d962b28da116aa2a640f18a9f1eca33c27b7cf6f18c53db654b81e31b363d4c7b64f73952e348a7b8cd9918ba3dbe5278c609edb31145aa8ac9158e2b0c71a8ca101e62e5c7a18cf9106e39b47b584751afd3dae4ec892b1c113da605c8e09141a38727b3cc6118b533c66788e349ecb2a5c6228ac9158603cc4ba8f43192633e45c08d2b06dd3d8e6f78c4515c62b245618d451aca33e469d88151eb633f27b0cae11e7e327c5a18945144a3aba7afcadd15ae3d227aecac5158637142288cd29eb72b145618639103237127accb470efe3aba7abcd51159d3d562b28d231987330c0eb4f5399da3a5a7a8c9c51bd13d3e53a8c8914de3b8e58c89b1136a26dc7714f4d90ca32e27a5ca2b1afa2cf27a4ca2b1e8f35f466b4f4595ba3bd265ccd39183a32e262bcdef18ae366a7a1cd2316c53d0634c8de899c332f456e8ad719c13cfe65e8add1d1e36a279ecac915863cee60c8dc89da72e9c7694f399be22b745708bec9e6f090c6454e9f95fe019c74f4f35952a2a4c7154f3395a2335a6d8cdb116be15da798ca21144a3c7c6934f2f92ce014c6a58e589e5b184c70e4f2b9816322a794c5f51bad3c9e44b8c8a9e4b2b6c6be4f239776301478f8b7d142e3c861b48eaa9e3f2e446cd4f1d964e2cbc6f04b6d952e394a633cd4318ce2db47154e3f9d2a38cc4768b64987f087443d8e351669373e6d68de31b9e101c1818e3f187d373e6d68de3080e373a78dc4f910ca0a146d98cf90eba35326b6ce9516c92e4e5c98d6c9e33245475e4f158c6a05b443d8c0915763c541868f189e1729cc6b78c9d1e163bf46558ca9168a3c6c64d8cd89e373a546d78b649e332d9c5f7833d1e2f2d846d14f159576162c604887b1d4a358c6c04f139d2e2da2786cf0d16cd3c466ba8d309e1f17346d24f0d9c9a0cf2785cc691936336474a4f0998e63b3c03b8b5c9bdb37b46768f079d2e3282782ca3f1c1d3c0e55d8f01981632ba77fcabd1816323277ec9b1136a3bee4b38ea2997b2a5c65e4ef9907a3b0a658c5a919613bde5f08ec29a3712c468d4ce194563a3c6704ef59afa3a32779cc9b19b13bc64a284b11cc6316c62e8bd71c453bbe01e8c729ddb2d547174ee999da342c7744eeb95162a346c04a7198ba36645858c60966b2cd453886210c760532538ca6d14e22dc2774c5651b3533c66788e969dcf10cc2428dd7171a3602772ce971941351e61b88571a8d379e029846d10be24e431082550ed21a3c6f34b8f957e309c5c74ccf957e30b46674de980a611b442f8939070237a2771c05308da217c310803b1bcd36566138c051b293b865e983690a992dd65d286d5001a2dd276fc9fb0daa16dc4a04edd974a154c4cc8b749db72e9c2a9869f0c8133d652b812d122233d276ccba7019221543204ed793f603240c989409dab27ec48288cd12813b4e584835f07d602da768cba70bfe011c3204ecf93f617fc20189409d9b2e942af867f16e93b2e4fd855f0e2a2502764ca570eae10f467a4ec796121d5c38080b69d8b2e940d58b749d872e940cc8b749d8327ec13889409d7f295c2fe8cf4983f078c61386cf090a307a6c6cbd11b19321e55f8c2d18162a245f48c210c7211d440c8c8704e935065f48c2d091635026cecb051b393af65828c5302d53aee627846496f327e46168b78986b30d42914eb998661fe275bcc470f9d3ad6618808e9d67311c565856a9d632f4c3584eaf97a60152756cbd3072d3aae5e981f89d532f4c2a64ea79856143a66acc4f19a93a965f48c2d0fd132ee6168cba93c32fa461688d0995f30b45f48cae959f30b45f48274991730b45f484e295832b046108c8a98732b1c61c8acf0e1530fe61f89e112853a8e029846d10be18ec6f44be797421d5c3618be69d432e842b18be6972b27845ca4b3192ce217c4758b309b0b28bc09688751b093a7e51784570ac2361274eca2f067608446c24e9b945e1d5c3608d849d3328bc1d48d8496fb1fdc0d68b7d0b961a12664c7f7199206b26e0c7f716fa370267bc33319ee0e6c2544b6b86662dac0658550996f32dc0c54e9783160a9c1924e95831610d42614e9384d61c3c2d1845296d309ac38786f916d12e2613585a3023934de69b82bc967b0dcc018873f0fb92cde1b982ef166e2cf2687c37300622cdc33e4cd799ae0dca670cce106e5324e1778483192624cc0274d1d85de00c468e83f899df0bbc2138b3c9a47348c1774cbd997a0b741774b6396c608dc0a14b3b82862cec6774b33966617b41074aeb841e343c5754ccb850e1ca45c48cca9a170a1c685811499b7336c1eb4c5d98ba028268fcd1f0a8a120a748c6ad09052fb641f8bed03a134c6698883e9d1f220c0e84d7d9afa0742746c031084e19f26d4c03110221f725c8cb911b5128b636a89371459283e36a855d141d3a2e36a83a69d131b541db4e878daa1e12742c5530c3e28b25dcc55306ae2ee2741c5530401))) (q (q (ReplayFast.packedGroup 6 0x322453a8b19187a31147dd8fa31f5e3e1c7da8a971a46075c2b28f5313ca322453a8b19187a31140818b8515d53eee7dd8e971f6d3ef632c8f3e9f7727446768d8b1f723d8c7cc4fb9988e13e47048b9d16c53ede6918c4516aa2a6454f884f1c6a32e47b180811f322e0427c8c930f722d8a5c2cac5158e2b0c54f8a9b17093d4e6f58d9b1ea53ed66f78d3f152e348a7d9c0a91ef53ec67d78fa313ca3e1c61e8c45158a29d45708ac71912327c7ca8b431a7e25146f781d70aca366c6768e971bd62a7c54d8b19144627447c982d90eee31f463d8ddf15d6040c7cc8c471c122eb47574f93958a2b0c60e8db29f5f3e8c5708da1193e2d0c7c38faf1e8a02a47bd8f4f1bd63a5c6e08c3d188a3e7c6b98cb9020d3dee4a28a2313a23dec7574faf9b423e8c7d78da116362e1c1c88f87187a31147c7898315922b0c6f78d3f109e2a6454f8cb9106e02045c08e911ec63eb47a78e370f723e4c69d4faf83ae15946cd8ced1d2e213c7d44fad9bde368458d8b8707222b8464f8b431f463e1c61e8c4513a233445038fab988e13e47048b9d1a753d8e5628ac31ec53ea65708c9f168625144f28b5514ea32246f58e3516322f245118eae9f473e8c5aa8f071e3e33b27d1ca971f4636845aa8f0719da348c69f8def03ae15946cd4fa78c123e9663d8dde9ef331f43594fa39f1e260c7d18b5518b2078c7494fa39f463de262bcce11ebe3e5469f8c569ef32d547838f1f19d93d8e7b180b09f472d547d18ce11ebe3e5469f8def03ae15946cd8ced1e0d3e8e7c7898317122d547838fa31ef236846f78d3f152e348a7d1c1d70aca366c6764f799e9e2c6c5aa8f0719da366c2b281d71bde34fc6918a231f0e3de432c8f449ef32d547838ced15c632f479c8d751b1625147c78983109e3a4c5e48eae99a32a6c54f8def187a2b145638ac302062dbc5c2cddf04823d8e6a28c1d1b653e665638ac31afd281e5638ac31afd3e1e7c38a071f323e846e08f991f0e3d8c7c78983140e2b8c65e8f391aea31145648deb1d2e33b454b8d8b1b362e1c4a285650722075c6f78d3f170a213c71b8b9717923abc5018a171c1231cc62387031e9a20dc6684b859f0e3d8c7c78f991bd62a5c6918da1170e2a7c54c8e971306281c6228f451f3e35cc71b882912ea2e147bc4fa195c632f479c8f631aea2d545708f4f144627447a886b70c9a1abc4b28b431b16396c64f8ced1d2e3e8471a884f1e7e3abc7568bad1c7202e44958c9501fe31ca7d0ce5b17923aba7cfcae1193e2b8c65e8f391aea33b46c5894516f63e765718bbb17962f1c67e8cf71f37206455d89531f193e4e27c8cf89f332d547838ced1f3237bc69f8f731b82281c7c38f631f1e2b8c65e8f391aea2d547838ced1b1625144c18b891e9e37bc69f8c1d144631145628ae11586368458d8c9f170e0e447c88e93109e3d147578bcb178e33f467b8a99153e3e4c5f28f6d1a5d3e4e69d889d1d2220645c08f931b893e660eb85651b353e5e6da8bff1a213e5658d8d229f2734e40404f9195c6288c65e8f391aea33b46c5894517923aba7c7cdc1196d281e5038f1f19d93d063b68f409f1b2b145618f571b8933c63538dbe9b172b845a18c9f1b3636842b281d71bde34fc6918b11162e346a503cb4115c22a5c5038f871d2e37ac7a78b551e0e1adc5138f50940f2d0c64f8da11a4634fc6f781d71a513db66048c45087e33ec4a98db49ec72d045aa8ae119c23d7c58d8c9f1a462d0c69f86b71bde075c2b28d9b19da3a5c7838deb1e9e3d445118d289ea327444f389e514ea29bc6818d571ea13e1e65e8b4116aa2b745708ad71f0e2c6c64f8b431ec6291c5158a4d1ebe35f46918d3f1bde075c2b28d9b19da3c1c7b28a29172e116459e8d291eda2f246238a071c293d8e7c38ae1193e2b8c7b18c631b1633b478f8f8716362b8464f8ae31ec6318c6c58ced1b3615940eb8def1a7e348c6788f8716362b8464f8ae31ec6318c69b8b5f18c2362c6768d9b0aca075c6f78b8707222d0c4698945194e34ec06b8d6914d228947564a07940e38227c5ca171f1303fc7564ca7951231145648ac30ba233e441b8e6d08ea329a62ccae1193e2d0c4a28bc9144a29726c5cae1193e2d0c4a28b1b170e0e445aa8f071eca11646c58bc9144a29726c5cb97188a2d045648ac71a52075c6f78d3f1ee63d140798f6b1a7617446c54f6395c23e1c64f8b431eb63c7c51e8ced16822d5456e8ad71e0e116469481d71bde34fc7b98f45017238745ee8f469ef32e047484f5b944a2b8464f8dc1196e260c5a1894516aa3d6c6238eaf175e2eb45e48e1d141a38240f18e929eb72b8464f8b43128a2c6c7ad83351ef2370465b8983168625145aa8def1a7e348c7a28eaf175e2eb45e481e31ed23a4a7bcc1d70aca366c6768f6517923aba7adcae1193e2c6c7ad8f791b8232dc4c18b8707222d0c4a28b55158e2b0c7578bad178e2f247b28ced19ee366c2b281d71ec602c40f18e931ed635fa7bcc4591e893d6e5708c9f16862c6c5aa8d231a7e37bc0eb85651b3633b474b81e308b23db471a8bc91ec13d762d48f8099e311647a24f6596aa3a5c0f18e349f0f3e1c7b28acb16822d5454c81e3153e33c46d08f7299e334fc6f781d70aca34a46788def03ae15945718cbd1e7233846ba8da1188a2d546a18bc912ea) (ReplayFast.packedGroup 6 0x29a46998f1f1ef92a7e23a8dc69efb3d8c6d08f9115c2327c5a189451b4a31cc50d8a691a6611647a289e513ce3df455e8b1b170e0e445a08d43158a2b1c6938a9f153634a40eb8def15123e9461e85f716de377c31c8fa89f4b3e446d08b1b170e0e446d28f5f15c22b8c64f8d37168625146398a1b14d234cc5a08d2903ae2a246f78a9b153e3d8c22c8f4511a63d6c5628ac71586359c59f8c4701722d7c6318c6116021cc40f08b6f0c1219547d24fa99f520592699cbc91d5d29a65708da11b4a31cc50d8c9f168625145718f5f1a6e3d8c7c88f6508b233b47a28f1f16f63e2c7568baf175a03fc7048c61141a38745af4da59b4a33b45708da1193e2d0c4a28f631f2211647a28f1f1ed62eb45bd4da595c2368464f8b431ec63e447b28459172e3dac7a24eb197922e5c4f1892b13b238346c38e391cb63ac448284a49d6302341bc86f11f423ac459f8da5195a29a42898d33132e3ad2699cc49042d3cb67968d32965716a45af4f639ec62d547838ced152e2cac6cd4fa998ea371a7c9ce971c692bae6918aea9ec73e3c4c18b5515c2368464f8b43128a3d8c7c98f071d2633b47d485891f2211647a24fa998e63e8478f4f939ec636845708c9f168625147c7898316aa3e4c6398f071d2633b478f8fa1942e2f247574f939ec62b846d08c9f1686234c4a28ae31ebe34dc7c88f5b1f1e260c5aa84591e0e3a4c7a28ced1e3e2f246b38b3f1d62184c5348d329ec7078c7c8cb551f223d8c4f289e7152e348c69f8def03ae15947a98d9b1e9e33b474b8f931f423ea47b18f91152e348c69f8def03ae15947a98f4f1b362a6c54f8cbd15ba2b5c4278f7319a228ac6be865916793e4e7a08e3499a32b846688c3d13a22b145638db91e7e242c5758ddf0dce090463e8d451f323e4c6238b93173a3822668cb43193e196479f4db9928a30f46398a191a7e37bc4f389e51a862b8c5708c9f1f4633f46068c1d1b5e07dc0f38d27157620646dc4fa19ec63e4454b8d231a7e37bc0eb85651ea63e847b94f639f222d547838ced152e348c69f8def03ae15946cd4fa99f523e4454b8d231a7e37bc0eb85651b3633b474b8f531e9e2a6c54f89e713ca2d545628ac71ee63e8461e889502062bac6ef82411a8a3d8c4ec8ae1109e3cfc64f8b431f26379c5c94f639e8238d26f3cb9d0e0638227d4cf9116aa2a5c7838ced1a4634fc6f781d70aca366a72bc45b1b593dce5a08d2903ae37bc7b98d3e9eaf3e547c38d9a9f233e447ab8e571f523d3c7d48f1f19da3a5c6f389e713ca2d544278f411c69379e32c8f449f532e447a94d73972e3daa72bcf571f22395c6d08ae1193e2d0c35b8b911ea6289c7a84e579f223d3c5c88f529eaf3e445aa8f071e3e33b26dccf571b713d0653a8a6f1e81345e78f8cec9f23368458d8b8707222b8464f8b4311a625145718f5f1a6e3d6c5628ac7153e2a6c7c88f451a2e3e2c59f8da51ef630f42628f4f1bd63d4c74b856503ae37bc5b78ddf02ca1b9c72b8c7d18e238a46b98f9f18e6281c50b8b4d1d5a33f45348d2f1f52318268bcf911e8a3e3c4c18b891e9e19646d08f5f16aa3c1c6768d9b0aca075c6f78f8f13062b8464f8b43128a288c7578bc91d2637045e38cf7177e2df45dd8ae31a6e3e8c67e8ead11a62c6c5c383911eb62cfc6b38c1d14d231845af876f1a76090c55d8d171a5d3ea65858eb29f3f37bc6d08b1b170e0e447af8dc115c2327c5a18f6b173a34ec42b8f9e9f1702e44958b5f18e63e2c6304d179a2e3a927c8cda116362e1c1c88ae1193e2d0c4a28ae31ebe3d6c7c78983109e3e447d48e9719da366c2b281d71bde379c71b8fa11e9e30f451189d11f4633f47b18da116362e1c1c88cd09ec73eac22e8f629f23213c7c7898316aa3c1c5c48e931f223d3a6f3cda11f523a5c4f389e515c2327c5a18945040a3e3c4c18a7514de2e5c5e48c5f1f22379c4de8e091f66311c6d08fa91d2e33b46cd856503ae37bc58d8b8707222b2456187031a760e2467c8f4d106d3ece6398a171d5d334622e8cd09f233d7c7c84fa397963aba7b1cf63140d330e54b8cc29eb73d6c7d18f1f19d93e8e7d18f5b1f66279c4f28c451a863d9478f8d7b1efa349a7d9cfb31eb62d0454b8d231a7e37bc0eb8d289f6f2a5c7d6cd231b363e1e69f8f870ac9330e6918cc31a513e1e6f781d69f673d6c7d98f5b1f0e3c7c6764f879eb63e8c4f28f87187a31145a08a7519123a5c6f58b191a52075c7b18fac9f673d147d98f1f19d93ece7c38fa313ca29d46448e971bd6196458c4f5b9f4628a45708f5b148e29346708c57193e33b45a189451f663d945cb8bc91c2a28047574fb39eb6315c6768e971bd63e8c5708ce1193e2d0c7af8f9516362b746be8a2b13ca3e1c65e8a7519122b5c58c8fb3187a31147db8b851f5d3ece7d98b3c9f5f040c5754f5b9eb6075c2b28faf1b3633b27d7cfa31eb6075c2b28faf13ce27946228d431eca35ec6cd8f7d1a4d3d6e7ad8def1a7e2a5c6914f5b9f5e3e8c7c38ae315c2368458d8c9f1eb62d0c69b8b5f18b2318c4a28c611eca33b46cd856503ae11647a280a91f6237bc5c38391173a329c69d4fb19ed638246398a031f113ebe7d189e51f0e29d46448faf1f623ed40eb85651ea62c647de8fa31f5e2b8c65e8f391aea3e1c7da8a971a46075c2b28f5313ca)) (q (ReplayFast.packedGroup 6 0x2b1c0488c7f1bb62c043418c751c0231ec7c5c7db187534ce7b38ae11b42327c5a1894515c63d7c69b8b4116aa15946948d9b19da34cc7c58f069a672b846d08c9f16862d045aa85651a52366c7a98ced1e9e3dec78349db94362b846d08c9f16861fac5718f5f1a6e3ea407f817318c2338c5af4cc39ebe36842b28d9b19da3a5c7b38ae1193e2d0c4a28ae31a6e36946a18cd916822d546948a171f523e84661836917762eb45e38f071966349c71a8f8b0bea090c3cd8e0913b6341a7becae11b42327c5a186b716aa3d4c6cd8f7d19da3c1a58ece6d1d7d334e29d8cd29f4f30447644fab9ece36845708c9f16862b8c7af8ac9158634bc67e8fab18c6306442b8d5494d322547a74cc395c2368464f8b43128a285c7574eb58c2638727d4cae11b42327c5a189451d593eae3098a451f553d9e5708da1193e2d0c4a286b715c63d7c6d28ac715863d147b38fa91d6a2b8c7af8ae11b42327c7a28fa916862c6c6d28ac71586330c5348a8905ca17d455e8c7f190a376c5098c630d06267c7298c7d053635fc67e8c471f5529a66618da11e8a3ea45a08a691a52075c6f78f671e3e33b44328fa69d6b31cc7b78cfd1eca2e145c88c631ea63ecc2fa8abd19093dbe7b78d369f572f5c70e4cc395c63d7c5708da1193e3d147d48b4114d234a40eb8def1ece2c6c5c3839116862b2456189d91bce330c7d58eb51a7633f467c829b045a2c740864fa99ece3d146d08b1b170e0e445708c9f16863d7c5aa8ae31f5234cc6398de71e9a3ac45708da1193e2d0c7af8ae30d4233f45c28c6318322d4a758cd3b1bde075c2b28d9b19da3a5c55e8b7f18c63d745c28eb09e9b34cc6398da115c23d9c64f8b430d6e3d345708da1193e2d0c7b38d3318e6379c7d48f45128a2c6c5c383911ebe2b8c69d86a119fa3d9475a4b85947e16a47a0cbd71c3934ce7d48da115c23d1464f8b43128a2b8c7af8b4116aa34cc6d28f411ece3d141728b85157a36845708a1b1f52327c5a18f5f15c617d45bf8c7f18c6284c7d78eb517be097c70e4d339bde075c2b28d291b3634cc7b28ced19fa3a5c1698e349e833ea47b38f451e8236847a28f6715c22e146688fa719da327c5a1894515c63d7c5638ac319ea36847a28f67170a33447d38ced14363ebc78f4cf598c610745808d7f0dfa33d478f8c111eca33f27a0cdef03ae15946cd8ced1d2e1dc47a04faf9b422b8451e8fa91ece3d1464f8b43128a2c6c5c3839115c63d7c7b28cfd1d5e1a845d78d3b04be38727d3cae1193e2d0c35b8b1b170e0e445628ac715863a5c6f58f4f1efa274404a8fab16de35fc08d85851f4d2e167d48da115c23d9c5718f5f193e34dc5a18de716563ad26bdcced1f253ea67a28da1163636945718ae11f522a241728abd0bea3e945bf8ddb1a2a37fa7d2cabd0bea113c6ed8d9f18ea11c2595c9d9143625147578ead175a03fc7048b2b18c13ea66d08ae11ece327c5a186b71f5236845708f671e8a327c5a186b715c63d7c6d28fa51af63e946d08ae11ece3d1458d8b8707222b8c7af8c9f168636946688f79188e3eac27c841d141a34ec6318bdf1c3935ee6f781d70aca3d4c7a78f7d13a230f47bc8c47083a38246318bb7147a38727d4cc731f523d366f781d70aca3d4c7d9cf4f144e05a47a84fa995c2368464f8b431ece379c4ec8f4516362e1c1c88da515c62b245618fa91f5634ec43f8cf9021a31c43598d5d089e2c7460c8cf49ef32b1c5618f791afd33464328f449f4b36845708f671e8a327c5a186b71f4a3d4c2b281d71bde21947d44f4193ce27945aa8deb1c6a3d047a74fa3942e3e8a7d4cae1193e2d0c6f389d916362e1c1c88da515922b0c7d58fa91a753dbe14d822d1edd3ac67588e349d6b3d146d08b1b170e0e445a08d2903ae37bc1c48d3a9f5334b469ecd3d19f13e967a781691ef9379e4ec8de69efb3d3c50c8c779ea23d3a7b3cf451ece0b945448b551e0e33b463b8f1e94d32b846d08c9f168625145718f5f1a6e285c7d18ead19fa03fc14d8c6098ef2d547838ced15c2368464f8b43128a37046d28f8f130634cc5128eaf1d262eec5df8bc716fa33dc3cd8f9b8486333a661ca3f15c2368464f8b430fd62b7456b8a1b1afa335c41e8bd91d86341469287d9071e387464b4f99907a3d1a7b3cf451f1e260c7b38f991ece330c6d08ae1193e2d0c4a28d331e3d330e6d08f5f1e8a2c6c5708c9f16861fac7c7898316aa2b8c5628add15862b5c5c48e931e9e330c51f8a2702d234146268c1d1afa1dc46e28cd705b220f467e829b045a38c2661cda510ca1dc460e8ac5158636cc1fa8d4519f607ec6614f9997123d3c7c7898316aa3c1c6d08ae1193e2d0c4a28f9918e628643b88f9b1e3d3e667498d331e3d317e20e8e009f372b846d08c9f168625147af8dc115c63e8c7918eaf19fa2f1c7cd8cf69d630b4c67e4d33944a34ca661cb39154a367a7b2ca251f453d8e2228f469ecf33b47838b549ef33de46964b119b3615940eb8def1a7e348c5888b171ecd36966d28f6319da366c2b281d71bde34fc54b8d229eb702e451e8e1c9f2330f46bf4f639b4a3d8c4f389e51f223d6c5a08f65153611646618b9717923d847588c73157a2a247d0846f0efe39fc62f8c1d03ee275471c8c4708ea3e6463b8dc69b4b2b846d08c9f168625146d28c731436) (ReplayFast.packedGroup 6 0xa6c7d24acb93a233b474b8f671efa3dcc6398a171a8633645aa8ac7158625145658fa11d5e35fc71a8bbf178e09646598d2719822aec1218c1d16cd3ece54b8f671efa3dcc6398a171b4a2b8c5628ae1158e2b0c7d98abd0bea2a241728c7f190a376c5098683133e31ec7298c7d14b2113c6bf8ddf188e13e45758f430d4e36fc2eb88ef1b2a32527d9cf67152e3d546958f731efa31cc50b8bd31e9e31dc4e8864d0d5e25945538e5b1d5e3e047564d9597be38ea7c1cb431f06318a7c0cbab01fe042c5ae8a5f192934ae5aa8f071ece3edc6764c8384863d863cd8d069efb3d9c7b98cbd16aa2b745708ad71efa28ac6708c571afa327c6768b431e0e25147b08ae11efa338464f8b430d6e315c6768b551e0e3d9c58d8f551ee6320c7b38f7d19c23e5469f8def03ae159458d8ae1193e2d0c5aa8c5719da3c1c6f38f43128a3a5c7b98d4319b22b245618d2b142e3e04623838919f210fc67d8fa11d5e38d45df8be51b2a32ca7c0ca1713b225146d28d4319b22d545718ae115922b0c7c08e091c6a2e845d681e91dc23aa46598c311b2a1e4c0af888b18e233e44038b6d0bea3eca641cc771e9e30f40818c8315d53d8659e8f6b175a2dea7d9c44f1c9d3df67b38f73197a3ce45aa8ae31aea3df47d98f671f6e3d847be8f6b172e2eb45d08de7128a1adc7b38f731b4a2d546a18ced1d2e37ac71a8a971a4634fc6f781d70aca29a46108a890bea3ddc5c98b8e9f67362c6768f070b1224ac4ec89e715c632f479c8d751b1633b474b84b117a63ecc54b892b13b23d9c5aa8ac9158611bc72d8e631c7217bc5db8ba1173a2e5c6b48b3f1e8638d462482af188a324c1798b2b1702316c2f18c1918e235527d9cfb3147e28946788bab175a383476a8e5e9ea331dc7a78a23154d3ece4ec8a171d5e3ab45d78bad01fe361c7058c95165729147114aa78d5e259472d8aa71c7129a65348c769ec33d9c5aa8f071f6e33b27becae3197a3ce46ba8f67158a2b845638f7d187a3d845a18d8b193e33b479f8e971bd62a5c413816915d63d3c483811b1bbe059463a8da5157a30746ec4aa7975a3aba7b0cf671a923d847db8cec9ec33df440781bd1ece3dcc5aa8f071c122eb47b08b551e0e379c7b38a971e863a5c0de8f811c6a3eb46f5880f187a36946958acb03d23d3c553810302362baa641ca971ece379c7a18da50712046c5538c471ef53df65718cbd1e7235d47b38f731b4a2d545708ac7158628fc7be8c8316561adc7b38f73144a36945aa8d4319da3a5c7838fb30bea37ac6f38f51152e34ac5448f431e7e35ec7b08be51eca2f1c0928b8f1a4d3df62588b431b16327c6768f3f1e0e279c4ec8f7d13b22b8c65e8f391aea289451f8e5d1c0604ac170846f1d1236fc682838f1c86325451a85a91c75380e4ec84b1144a33c47568bad01fe38346c185a91616316a7becf7d144a2f4c32686af1d9e396c7014f7d9f662af42fa8c8518b616a46588cf108de38ec5db8e38996316a44ec8baf175a32c47064e039cbe2eac6784e5d944a2f4c72d8e5d19e23ab46df8bab106a397a641cf67152e366c2b281d71bde348c69f4b2b9ece3dcc5aa8ae315c22cac7b38fad19052cae79f8c9f1eae34dc6768b2b1e0d3eb654b8fac99072a5c35b8f671b4a2d546768f071f6627646f38f4315960e241728a9715c62b845648ac7158633e455388371aca113c7368c831c0534ce3818b9d1c7134ae1728a891ece36945aa8ae315c22b1c5618ced1e0e2af42fa89d9159632146ed8683133e31d46758b6d18fa11c40288f1d8ed63c74556807c9d231eb459c4f2d958a2b0c7964fb99f7235e27d5cc6d1d493ee667d843e9eab3d547a94c779e9e288c63b4acb9596348c7dc4b41928a3abc7568baf179603fc70e8a709ecb2b8c5708c9f168633f44a28f649af73d9c6bd8b5499e328947574d7b9e7e3d847ab8bc91af53d365628ac310ca3cb63b88db29cff1dfc73f8cac9ac7358c5b34cc3943a2f1c52e4fa997ae3d6a7c7cadd15ae3e3c51d8d7d19ad3e3e50d8ae11b42327c5a187eb15ba2b5c7cc8d049ecf3d9c6d08b1b170e0e446d28f8f1f5231cc55e8cc303ae37bc7968fa918e636845708da51f1e2c6c5c38391157a330c0eb8a1b1bde327c5a187eb0bea11d47a68c7f16de284c6784fa99ece16247d48f6715c2368464f8b4311a62c6c5c3839116822d546948f1f03ae33b46f78e971e0e34fc7b5892b1bce2e845cb8b3f1ad234ec71a8c4518920abc7d58e9106de0bcc6958b809f1f3d9c6d08ae1193e2d0c4a28f5f1b822b8c7c789831a6631cc7be86591e9e37ac5c48f531d2e2e447d08fa316f638dc67e86171f393df66998c731efa276c5c84d339a66075c7b38ae11b42327c5a18f8f13063ac444a87a11e9e37ac5c48f9f1ea53ac67588ced1f523c7a758cd3303ae37bc69f8f6715c2368464f8b4311a61adc58d8b8707222d546a18e971e0e37ac7588f6b1256379c7c08c771e9e3c7c5d08b3f1ad234ec71a8a1f055e3eac6938e9105e63db2796cc3d0bee3d345b74f9f9d2e3e045c88f9f1c6d3ece5aa8e971e0e37ac7d94fa9947e36847af8f6715c62b8464f8d3716861fac4a28a251f523abc6df8baf14ce3cb279ec5d11e793ac67b38ae11b42327c5a18b551bd632847a7892b1ef53d365448abd1b422c6c5718ac515c2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35625a9cb1b1a4634fc6f78cab14e62edc5a98b151ade327464d8cd91d2a31a47198efd168a2dc45d18b99193e2d0c1e38ef114521db459a8abd151215b423a8dc7002632047b688ed19953db67ae8b5f148e29344948e1516d62eec6464b539636348c69f8def195629cc5db8d6f193a326c66c8e9518d238cc77e8b4516e2275c5cc8b53078e3bc47b687eb0eda2cd455e8a890ada11d46e38013190224a45b5858b1976332c6268e3f1c1228fc51281bd1a092d4e58d8d231a7e37bc5398cab1ade326c66c8e9518d23bf45a28b9917460e147cf8adf1aea291c5268a511a6a3bc45148e151792332a672c99f18e21a0c7238dc919ca357a7b6cd1b14ae34d27cfc671193d36ae50c8d1b0fd619646828a05147a28ec1c78daa9d632f044578c78976f2edc6f78b071a7d2cf65158b3c93b70da47554f9d9a9a2d62654c58b1d493bf677e89b719512c1e54b8d229cbb33b47724e03952e348a5dbcbb71c0639727d5ca8908ea18e47d58dc69c0735bc64d8cd9152e348c65e8b9713ce32ac5398c731d2a31a477e8b4516e227541e38e03166a2af45448c1d12522dac23a8c8717d2162c6e38683133e004c0d98c75199631c46408e7908e223b450b8c8d19762fcc5fb8bf9180605dc281802115ea33247178ee1160e2c345898a31128a11bc29c8d591c72311c6f08cff059e2d8c1428dc89bc311646f08d2d154a23f47264e4382162d725a0c971168136ce6378db29c0729cc6d78b449a6b2d0c2588385193e34d46f98b0f162a294c66d4d598962356272ecd6f1de53d9675282c519153c6e1c48f1a97db1a440f084ab187137c656d8bed1be135ee54482e50b4e2dca73ac47516e5361e31a83131b0e39d46fb4c19822208f44dc4d878c6a361a763cba71d8d2e06088823d1c993bce7798ef0992732947784c4998d23bcc74a4b3f957636e643d858b16cd29a643d8b6695eb2bec57a8e2c976f2edc5348ef11ea233625c7c9671bd129a66b78c9b19b232746558a731b5e2d1477e8e9518d13b865df8ee09b0f0c4c6d14d6390f62aec242858b1ac62ce2731cd9f059235725dbcd6f1f122edc64d8cd91cc635bc64d8cd9151217d455e8a971a4632f464e8cab14e6078c6c381e31ade326c66c8a890bea2af41728ddb133e004c5c58c670ee2307a6c3ce9518d23bf45a28b711736275424286cf1ed23ecc6eb8b6b0d06267c63e8e291996361c5c9847510ae185c5348b8f128a396c6dc8221059e38326dccb4315122af42fa8dd71b721a0a5c7cbc718e628545cd8ea913e208845c78cbc976f3bc47a88cd89cc73a547194b3d9b5215dc7478ad116792e3e6228db913822dde5a182770ce229fc6d68b7717b636645868cfc94d32be457a8b0f1d6614d26dccda9193e36e472689711d1d36e66d482b91d1d2d0615c8e4c9b0f2af40f185f50d9e375c3418b61090a31cc6188369199230141898acb1dcd317e5238a4d1c293e962fa8a89157a0b946ed8c7508e23e9462f8d2c9de33a545b24f6198123d827d9c6cf157a30246d34b11957a2eec5e38c8d1a4d3bf677e8ca89ed3078c3678c1f171a375a7c4cd6f193a2cd46348c9b19b23a5259acefd16693d466b78c9a9e9732f456e8ad71e95338e2ea8f4e95d7290c7614d8b859e3822565cbef1b4534ae3cd8ace98ef290c77b4c8394c228127aacbd51c1d33863cd8b830a02375a7d1cdeb1d2e3edc6764f7d871e36fa7c5cac5158e16147c54da597562ea47074f679ece36946a18cd916aa2b847b98f7d18e6285c7d18ce118ae327c7ca8ced168634fc74b89451bde075c2b28f55157a17d45448c829eab2b847d18ce1193e2d0c35b8c5719da2d547838f6716363d5456e8d7d14563dcc65e8ad71e9e31dc6958f671ee62d547d18c5719da3c1c5708ce1193e2d0c35b8b1b1eaa31dc61e8f4f1f2a34fc6f781d70aca2b2a695c65916793e8e7b38f7d1b4a2b8c5628ae1158e3e8c54b8d2b157a17d45448d8b187a31fc6ed8b010d06267c7188c7b0bee3e2c5754d8b9b160b84744894509623d9c7be8d2b151217d455e8a9715c632f479c8d751ee631cc50b8da5158a2b1c23a8c7f1bb62c043418c5b18f6338c62786a718762baa6c5cf671efa34ac5448d8b19da17d455e8a971a4634fc6f781d70aca3a5c7b98c73142e36946a18cd916aa320e7d08eaf1c6a2eec5df8bc71966320c6934d2b9b1633b474b8deb1f463d3c32c8d2b1b1633b474b8deb1e9e27447d18f671ee63df46398a1718ee3d4432686af0172396c7c48c949b173e8c6958ae3197a3ce46ba8f671ee63df46398a171b1625147578ead175e2eb407f8f6916213e8e6958f671ee63df46398a171a8633645aa8ae315c22a5c7db8f551a4633b469f8e971bde075c2b28fa31ece2a5c7aa8ae3197a3ce46ba8f7d1ee631cc50b8da515c22b1c5618fb3187a3bc47d98c3d1a563d9c54b8d231a7e37bc0eb85651f6e2b8c65e8f391aea3df45628ac71586274456584b1012a2bac08d85851bbe1b9c63e8d7f188e13e420e8f4318b62e745ef8a3d1b0e388a778cf4f157a17d45448c7f190a376c5098683133e394c63e8d7f188e36547788b411d5e12c45e58c5c9f473cfc64f8b431a6e1adc4a28fa31f423abc7568cfd1c6a2eec5df8bc7186203fc6598d2718c21e4c0828243197e093c6b08b831e9e36e463b4d9588ba) (ReplayFast.packedGroup 6 0x2b7456b8f629fa7289469a89451d561fac6308faf14ce3f4c63949cd939a272c7074e7598a239d267fca4319fd39d655e8e7498d73d9c61485f51bb139d660e8f6718522b1456e8ac315ae2a2473a8c6b002635147358ae908c637527baca1318fd3f5e7b38f9316a93f567ea8fd703ed33be5a3877f02622f4c6c98e431d552a5e54b8a2b19de3c946be8ad91eea26da6d8ca9719de26dc6d88f551685370654b89b69f4b2a5c7d24d1d952e0a4468e4f43952e3d0a65bca971a392cde54b8b369c6f32dc71b4cf79b8233da6ffca971bfd380654b8e009ca72a5c7294e31952e38c25c4ccb7171135d654b8cee9d2732dc7494d319aea34c2691ca971a452e1e54b8b869faf2d544f28ee49fab2d544f38ee49f2708847724fd19fa23e4a7e9ca3f1a4929465288a5314e13f467b38b5500e63b925fecf6716aa36a64768ee49be327744ef8e149cbb2d547b3814f00e63c7c72e4fad9a863eb46934c77933631da699c5c71d353a7e60d8e9e9e8328f47a04cff97b20aec1a48ec2972728547584aad955a34426f0c7510b2e331a5a2cee316892dde3698d8a9cf3184c70e4b1b86922e7c22d8be11b5929de2b6874d1ab631bc6e34e5798122b3a5edcb9f001e2f6c40a8e5696e70e3c6924ddb9bb629dc5b94ae796a22b9c6884de9829e3e8267ccabd043a162c65d4ef994762f6477c4d6598261a8474f86891a2139a67348d651a9a33e259acb4f16692d6e6348b2f19b23a527a9cf531e9d26de6778c9f0aed3ce67468adb1af932f65398cab16e23bf46b78c489e9728ac7a58b071f8d34c61c28d3115b232f479c8fc71d1e337a698ccbd1e723f1c6988cde996f260c6e08cb69d4726d44d88967136e3a8a6f6ca7319563ed2745ce8b06a52ab674d84e09c0739dc0604eb393ce3ba67748ee4965f326c6858d289b8b37144398d5a960f343c7468e2995a235f27a8c44f1cc536067d386b31a592fee5fd8d809f0b29147c24bb79c1e073463c4ab398ba2f6c62d83ed16552c5e5ef8b2a94ff2a2422c82e51bb52a6e23a8a891cea2a6c6e34f21977e3c826e7ca7f1b9d3f1e7e38b171a462aca64eca8908ea37724edcbbf13b52ace7e38ab31a7e37bc5398cab193a34fc6f78cab14e63f1c5898b0b162a26bc6ac8d6f1dfa2dc45db83c700a23d4459a8a89157a30747148c1d157a2a247e38b13162a24a45838fca9c533f1424281e31ed2375c341899f19d639147278c7d1c52113c48e8b2f08ea215c5a08c3900fa3acc7768aad1c0532765a28efd1ade259c64e8ded13ca2d6c6f44e038b8e1daa7a8cd3f1bde36bc7788f5119b12ede6a48bb69f97326c5b54fc59f8a38ca583c58b19b53f1e7e38def160e34fa7e3ca93152a3f1c5a28efd1ade31227e7cbff1b013f1e54b8fc71bde348c69f4c17982e3a6a7e3cfc7144a332a7e3cfc71ab235bc7e78abd15123f2c64d8cd91d2a2e6c54a8a931dfa2dc42198cbd1c062edc4eb8b1b0ada11d46e38683002606cc63a8ceb190239e42388ccb16ee10cc55e856d151211d46e3801317161a0c65e89d7178e378424281e31ed22e4c7cf8b4119fe0884699846f16f537864948e3296ef2dac2c58fc9190e32347778cbb1be638fc5dd8cc90a0605dc0108ae5161a14e45bb8de1188e329a5bbcb0d1736275c5bb8cff0a1a3dac6f84d4198623aa25bbcb771c7e08846048d4096ef3aa44a2846f1a3638e44958b771b512fd60f18bf517fa3b9a7e7cd49176d3f360678f9f171a2d8a7e5cd6f1de2326c66c4fc983c63eca59ecbd91d893f1e7e38daf1f1136a659e8da89f8f35bc7788c9b19b13f166528e949f87290c7074ee1942e3b8266dc47519b53f067b88bcb1d5d3efe4bd88a71c5d3eee67d8db49f7b32cc66c4fb59dfa2d127bbcc2d178e3dda653ce3908de3aba672cefd16e1336e6e38f6d802631d46408cbb02ee3db257bcafb15ee01f26f9cafb15ee0eea6f8cbd313ae2e8c4d78b0d1be237cc66d8a451e2333d47574da99b5233947884fb1947e16246df4c598e9a371a672cadb19fd2dde56c8cfe96c71d346ec4eef82da300c7b24f9f82961dc459c4d87980a361a7b6c0211bf53a9655d8ea499eb04ac1708ecf141d35066a08cfe99a3357c6e4857f1a9935666b78c4896a7078c2428abd00a20f1c6048fb30b163234555833d19d6393c597857896372c6c6918d3f1bde32ac5398bb716a635646b78c9d1936336474a8c691dfa2d145b88ba313ae34d42428ef114522e6c6688b3515121b3c21981e319ea35245db4cf5957a3ecc0288dd716d61a0c6658ceb1c9e28745e38b2f18be01f45af89fb148a383a668cb1b1a4634fc6f78cd91de229cc6688b449ab32d4c58d8d231a7e37bc6558a731ade327464d8cd91d2a31a477e8b4516e235647788cd1166a2a240f18cf51636348c69f8def1ade326c55e81e30d9e2a241e38dd719963da4622899f19b23bc45cd8a29174634d45db8f6d18be28747cf8eef17fa2fec5f28af516c61c0c007861716ee327a777cc45133e078c3678a89173628a44eb8ba31a6a09dc7738bf317ea2fe46068af51dde31144788295193e2ddc5c94eef9c1e27ec716863d1dde2c046728f7116c62f6c381800f1b5933d67d98b6a99a32c6c6918d3f1bde36ba7d7cd35128a34646304f9f870a3e7c56f8d749edb2f1c6654d599a922eda69acd3514a2)) (q (ReplayFast.packedGroup 6 0x3d2a7d1cb7f1ebe315c6768fa296ff2dfc6d08d431e7e3e1c6764f3f96fe36847d14d4396fe350c79f8da118d633b473a4c6b96fe36847c34e759cea18e47968bfd1ee53cb673a8abb019e3cb46378c6a9a872dfc6d08d4319da3f5c7b94d4396fe36847c34b7f96fe350c63a83f5183a3d3263acc1d18ea33045c38ced1d2e37ac73a8b7f1812350c68b8c73147e2aec69a87eb159e35ec6268f4f144e05a46824b879cea2dfc6048d431a2e31cc51f8abb1a6a1fac5c38391158a2b1c6cd856503ae37bc78f8a2510ca254c3b88f4d1f1a0fd43bb8c4d19f631ec6928d051b96313c3e58aa11ee92dfe5bf8ce319da3d5c6a18ae315c2327c69b8f4519fa3dbc65c8ae315c2327c6a18f4519fa3dbc5bf8ce319da366c2b281d71bde345c6398d35170e0e445af844f15923e1469d4cb998c2293c6318b01083a304465c8ebe95933d9c6148ac9158613e43508d3d1cc53d1668b8c7316fe338c6768f4515ba3d9c53a8c8914de05a47718b8911da3c7a56ecae315c2327c69b8d3517a22b747a28b7f19c633b468b8c731a6a3d9c5af8b8517123d3c2b88f1e95bb318419f87eb15ba2b5c6be8cd7107a2f646418d8896ff350c68b8c73147e39d455d8ae315c2327c69a8f6718522b1c5618a890bea0b945bf8a7f18c61a0c4cf8d1519d62db463e854f00a23c746a18ae115c63d9c6148c9f1ede11747d24f1d99fa2f5c70e8c471e393d166a18d1718e639d455d8b5515c2327c69a8f6718522b8c7498f45151217d41728b7f14fe318c3418b8516da365467e4f4596aa38d474b8ced1ece3a4c71b8f4f076a3c7a65cc86508ba32e26a1cd431e8a397468b8c731a863d1460e8e6b19da162451f8d350fd626dc73a8abb1ece30a479480131e3e32045128f911a0926de4db8f1e9cd7162473a8abb16aa312469a87eb170e0e447b38c29158a2b1c7358fd11fae2a242fa879b1bae1a0c0098d2918f632040eb8f911bde281464b8c4f16de195461d4d439a2e31cc51f8e7515762b8c5708c9f1a6e3d9c6148d4319b22d547ab8d2319da34fc7838def13e2075c2b28f731d622ff454485f518121e6c6eb8d07133e004c1218c71190232cc6978d2b177e3d0c6268fd316163e0a697cd1718e62b8464f8d3515c634bc5f28cfd1e7a2e146314f2995123ca264bc5891a6a1fac5028a3f15ba2b5c6be804d19ae325c5ee8e789a2f345c7db8c851a2e352450d8e7515762b8c5708c9f1a6e34d43f589451ea63ac47908ced1b362df42b28c030486075c6f78b1d15c62b8464f8d371f6e286c69a87eb15ba2b5c5e58fd51f5e05cc5af8a3d1f312c7667e8f6f163a39d46268c8b1982219422e8fd8963b2c745718ae1193e3dbc1868a1b1a6a1fac5c3839116be113c0828a3d1a4a341462786a7187a33745b788931f152c766308a4f071e318c5028b01083a304461e8b1d140d3d4e5708c9f1f6e345c5aa8c491cea2e1c1c88ae3158a2b1c6948f1f1722075c6768f531bde338c7bc8f6f19fa3e3c61e809516de161408d89531bbe353c7a64f799a9239d47b38c2915c62b84432877112a63de47a6841d05b234e4718854f1ea132167a28e6b136e3c7c6764f919cea31344a98e569f333e646924f7598762dba68bcfb71a2e17d473a8c0915762a247b38c290f36375c0098c811a5631344cf8c7d1f6e352450d8ae315c2327c69b8d350fd62b745638ac315ae3dd41c78d7d18c2335c5af8a3b17ba38746828c471f213dd67b38c29140a349461e8f749a2f345c7b38c291f6e35242fa8e75157634d45708c9f15c62b745638ac315ae0b946428a7f18fe318c4cf8a1318fa35fc6238e1d17ba35f466b4d179cba3d127e8cfd116a939765aa8f671cba38d47498e970442345a7dbca1b1cea2aec69a89451ece30a46a18cd91eae348c6768d3f1bde075c2b28f731d622ff454485f51ec2090c7908cb29fab34d44a28fad97963aaa7d1ceb11ee53d564a98e569f872e947e14f879b36348c7c34e759cea3d546d08fa31e9e3eb40f382cb1faa3edc6764f559cea2d547aa8fa31f5a3e547db8f4f1a7e33b46f78f071b5e079c7ea4f559eaa34d43f58dd51cea350c4e58f53147e3cc47b1c1691a093f667b38c2915c62b842388d9f1a5a113c20e8e009eab3d5473a8d431fb237bc0eb85651ea6366c6768d2705963f527eccf551cea350c7ec8d3f1a4639d45c88eb11ec633da7eccf531b3633b469382cb1fa9272e73a8b911d62272c67b49b79ece29d46448a6f091e08844db4f559cea350c7aa8d2719ee366c7588b909eab39d453a8c8914de079c7718f631f4526de5c48ee299c73d9c5aa8e971e0e37ac6718e349d633d9c5aa8e971e0e37ac1da8f4e9bab2d5473a8f671a86375473a8eb09bab349c67b8e971e0e37ac7a783b51e3d3ac67588da11f463d3c7b38b551ee60ed47838fb719d93ac66ea8eb09cd73d9c5aa8e971e0e37ac3698f4e9bab15940eb8def1a7e348c4e58b909d633d9c5aa8f531b3633b474b8f070da617541da8e351ee63d147b18d35026a31cc50a8d4319b23ac46598c051baa0fd467d8e6a9bab30747a64e6b942a3ac46598793183a372a73ac4751ce92ff65aa8e9717fa38d24e5cda11ebe2b8c5708c9f1a6e289469a87eb128a04d456e8ad7178e3aac7b18c791fa62d7c51e8d251a0a244c6398d7d037a335c5ee8e1c9ec7) (ReplayFast.packedGroup 6 0x38aa5facee51d0f2a545498ce495bf294c5278b0f15be318a705cee51f6938366398a3f175a27647068ecf0bae3a1c7054e0d98e6276451f8bad1756397c7328e0d0ae63a1e0de8dbe9c273b047094c9597a604d40988b470efe3a3c64a8e8718e63b045fa8a25147e33c47568bab08622d744ec8b5297eb2fd46268b47026a3a3c7438ec118e62d0c67780751cc204c45e98a25147e34144078ee897eb3a1c6398bf513b22d1c09a8e8f1d0e3b046398b4319de39840988bd3144a28fc774ce17174a2d725facfc71f4604d42588b4319de280c5fa8a871b820e446808d0b0aca366c64a8a591a363ba47b38fa51d1a367462e8bcb168e1dfc5a989f5144a3aaa7d2c29104422d4a6ceca6318222c04116841d1f4e1a2c3d884e11aee344416987a71c663a546938f271e6e3672743cfc71f4604d42588b4319de280c64a8b470efe2dfc62e80ff142e296468d8b0d150e37041c88d011a1615946cd8bf51ece01d468c8f211d5a2eec5e489eb16a608841da8e8d045a3a1c626838f1a4a28ec66b897b1a4e3a5471f8c6905a63e9459a4e879f463f1c09a8b4319de280c64a8a591a362a1c7b38b5304423a3411683b513ca30a46088dc10722340468585651b3633b474b8bf5152a2a4c7438e351c7e2cd477e8cd91a4e2afc5b88cb3187e32bc219816d0d1635846408d070d12004c55b8d1116c617cc7644e879f462a4c54a82d31a221a240038be319f6121460e8b38992b04d45a18cef10c632547438a5f1eb2285c5a3877f02622f4c4f58b5313e227cc7568cf11756390a743cf59142e04d45a18cef10c632545a3877f1d0e35945a98821141228f470f4ed198d22cd26b2c135168633bc4318c951aca3b445aa4d65968e1dfc7308a3d1aca33c27decfbd1d292d565a3877f026a2d0c6778863192a3d6450b8a091cc228f47114a09975e3aaa768c135168633bc4f68f5910c632547308bd3061e0da47688a0917ba385a504ce61026238f45048e2296a73e8c09a8b43150e37041c88d011a1615946cd8ced1d1e218c61c8e409eb33d6409a8b4319de218c64a8a0313be12c47308c73148a2d4c5aa8c5d15662f2c5eb8f931656311c39e8bb51b9a12747628e169b9b3f1c09a8b43150e37041c88def1a763d9c7468bb507123a1c43380431b9a0a1462185fb1b12313441e8cd715fe306c6c285c3021a33325dac135168633bc74388671cc2365c41e8e1696ab3e8c09a8b4317ea3d646778a871b820e446808d0b0aca366c5318863192a31cc5228ced1d1e39845aa8c691d2a349c5da89d900ee30e45054b5598e62d544eb8fb49417282c6b2cbaf1c452ed67e38b531bde04d45a18cef10c632546398a45168e3a3c7608a031b062a1c7b38dc1072239840988bd3144a2d7458b8bb5174a34ec7c98cd71d1a25ec14d8d6496ab04d45a18cef10c632546398a45168e3a3c760813117a628945ae8ba31f69298e6068c0b193f38cc6938e9496a73e8c09a8b4319de218c64a8c73148a2d1c7478ec11eb2280c6c18bf517a629cc6558d6f18923f147e58ded1dfa2e8c4eb8b711c26288c5a98b349eb33ba45a3877f179233c2774cfa3026a3a3c5a18a871b820e446808e87101623b47038ee91d453e4e5228e610c26388a5facbf51f6a3e8c7e3813516862a1c6e083911a02342c2b28d9b19da2f1c50e8f671f263e8c09a8b4319de398470b8a8719be37041c88d011a1615946cd8ced1d2e2fd44b38bc7143a280c7438867168e1dfc2588f071e6a13847ac8a5914ba346c4768e35193e31747558bd90576298c6c44f599f4604d45a18cef150e37041c88d011a1615946cd8ced1e0e398470b8e8710c632545208bdd1eb227c470f4f59978e2d1c3bf8cf09f273a347c98f58993f08b46088c0d05a62b9a568ca8716862b4466f4e8f9f462d0c5438dc1072234047598b4e9f6b2a545498fb4950f2d0c6778a03161e2c5468d4c399dca3a8a5fac135168633bc5fa89af143a27e45a38bd318e63b044eb8a3f1c2533be7e38a2b1e672b4c7b38f3319bd2fd609a8bf513be12c45a18a0318b6398470b8a41136226bc5e389f919dd280e5018d3093bf2c2c5868d831a612fd65e38b470efe3462501cadf15b6337a62cc56d18b1334641b828119a1364e56c8adb166e28ac67e8dc099a70a146694b3795a22cda598cb351dfa0b2c0f38b3099df285c6774a0b9416280c6c94ee783c61b3c7734c6598a231927e6c5a70d9e3f326d3c21d157a369a557c6cf155e2fd25bbc9d116ed276e50b89da9a57302455f8d2a971f352c5c74ed9949a3b6276dc9df1db53b464ef8ed09d8f2a3c7634af995f22a1c61c4b9594962e5266fccdf193e3a3a7b3cc9f0aed329e5128ca694ef2af453b4fa588b23e92670cabf19c1351e6138d469a0f2afc6834f29957a3ca27d5cabf1f553da62198f689ec32afc7b04f7d94363df25bbcb9d16ed362e5ce8d8a996329146584f7b876a3dea793cabb1e4d315e51e8e1c991b2afc6464f21942e3c8258bc3ed162d3bee5a78efa9ebf1b4c7044acb959636d27a3ca8d151e368a714cd751c522cda56acfc715aa2b6c7a34ad39f8e2b4c56c8f469e4b35d42bb8f251afa318c56c8c9e93ff12c44ff4cdf99be3f1e7d18fc696ff2f2c68c4f379576300c79b4fa3983a3e8c5bf8f5f18ae33b47b38b551e0e3dcc1108bfd1e5a))) (q (q (ReplayFast.packedGroup 6 0x2aec43d8f0c9dcf30147734fc995123f2267ccc6d19f1310e6218fc5168633344b38a8719be2b6c4b88b751f4633344b38a871576122c7b68a9b0eda2cd25bac92916d5387e2458cba948315b454d4c43999a12140a58b43078e29b45438cdf16821a0c19e8c4315362cc45b54c6591be3a6a785cfc71e7e2ed455d8ccd0b16122c65d8c8100260cf434583c718e62a1c5a18f6719de3c2c4ef8c1719be335c5a08375090a3ef46324f0b98e6285c5e989eb168633bc5018a870962346c62d8a3d1e16290470f818919bd29066398a17168633bc50184b118ba29047d64c6581fe31927decfa3136a0e446808d0b0aca2f245df8fbd1c65305e58085c7182d29062588b4319de280c62e8c5b17ae33344b382e115a229044e08b749e1731cc50b8bd3199a259c08581731e16349270fcfa319d633341e389eb12ce31cc5a18cef136a0e445018a870962346c62d8051147a15e455589fb1e16387c6928c3d0d4e337c28a8e5114f602746e38b6f1bde3e22785cba313623a3c2eb88ef1c8227545ae4f899e163e22773c313061a121455e8a8903c61b3c7738f289ed32af45448f689dcf3b9c3418bef1e2d3cfe7d18ccd12ce3cfc4df8c1d18e6285c64a8bd3078e2e8c4d88b43136a0e446808d0b0aca366c6768e97150e31ac6348d591d2a37bc66c8d27178e308c5c98c791c6a32cc615809b090a30141868ad119be0ae45a089b91b0e222c1278ba715963aac60d8e3d08dd31ae7d18c6b1ade37bc7d18f3f183a31cc64a8ccd078e2d0c4da83911a02342c2b28d9b150e2d9474a8cd91a4e2a7c5c9868319660dd47c34b659e7e307466683c712ce26c45438b4316ca33c454f8c230d0638cc2428f8699e33e8c7e38ccd12ce26f46398a17168626d41c88d011a1615946cd8a871ece349c6788f81199a259c4de89bf183a29fc60e8ccd078e259c5a18a870eda38cc242884f1f3e222c5a08cde94ff2cd455e8865199a0f1c6398b4319de26d41c88a0309622a2453f8de508b21a0c4cf80131c8e31c45c58f1b1a763e7c7198bc91f42329c3bf8ab3188e3a0c62d8d8d160239fc62e4f819d1a3e0473a8b4319de280c6668967137a26fc60e8a6b18e626d41c88a8709622a2454d8683133e391463e8e39183a2a6c3418ccd078e2d0c54384851682337a71cce331bd211bc71c8c47059e02e469d8c5b050a2c045f64e75966a355c32c8d0298d7307466683c712ce26c45368b43150e326c7e58cd918462cc474a8e331536121466f8b410d053e1e5a08cde9cff08b47d34f9f890a3e7a678cfc7076a088471f8b351d1a121455e8fcc9f0333344b389d51f013cfe7d189b50722340468585651b363dcc6938b431d2a31a46b68ccd12ce2a1c79f8fa3168633bc4da83911a02342c2b28d9b140612c423a8b351f261db45668a6318b93cfe66f8ccd057230744b38d6d17363a546348c4d078e3cfc7198e3f17921db459a8a89153629dc3418c451682309473f8cf09f031abc72d8f809e7f333415c8c4d078e2d0c6778a03096212145a087771ab6185c7c98c5c953f29b460e8b31157a1d345448a9e9a672bfc6098d329a872a1c5a188a719bd36865458a8f18013cb66608dfc983726d41c88b4319de280c2588bd917c231740928d3a999b3e8c4da83911a02342c2b28d9b199a398460d8f350d153e4e41e8ad0999b3e8c4da83911a02342c2b28d9b19da36746668c1d14163e4a5fece651d893dce2228ad094173e8c79a899f153533367d189b50722340468585651b3633b474b8deb1d1e0b2c0f38b8e95372af454d4c239f4626d41c88d011a1615946cd8ced1d2e37ac7478851184536164e08b8e98cb28ec6324c1b976a2aec60d8897183a32ea60dcb43150e337a621cbb515762a1c5a18cbb112e337a6e6c3b517e92ed65438b43154f05dc66f4f8192ca19346398a1717a62d0c6778eaf1d5a3e045534f939f4626d41c88d011a1615946cd8ced1d2e37ac5498ee3952a3b8c5b84ab385c23a242378c73142e2f4c51e8d2505662b445d28bdd141e27cc71d4b559d9a1ad270fcd0514762b4272ccfa3152a2a4c72c4d659e4232ca4daca871369390e15d8ad49b7b3e8c54a8a9313662d845848b05061a0c4c1ba8dbc9eb32e6c1108f6a9e673ccc7e34ad19f8e2b4c5a18ad11ece335a686cfa31456366c7148d0c956f2e245b48ca110a224a45a78b8e987f2144611c929171d26d65a18dc09c1b3a546348e330eda2cd2702ce971c6a3ed26cec9e517e9343668685649767153c3598d1516c534c63388cef1a612d8e7d18f350ada10cc6ee8ab116c53bd677a8fc69e933d247e349ff9afa35d2529ca5314b2330e5a18d1b1405293e7568fa314ce293c6398bd319862514170846f1d1e27fc7448391147e36fc68081bd101e342c67a856517462ecc6cd8e3919da382a661ca670a1a10c45e98cc314ba2eac6ce8e0513ce3832702cfa30fd631cc7028c73141a203c6df4e05947e349470789cd189a3b5470289b1136a308c4b380531c1637d46768cf71aa63cdc5be4d9d9f462eac5278c731d1e27fc1c88a3f1a02342c2b28d9b19da383461c89e91c0e38142b98edf1b7e203c72f4fa5936226bc14882211c093ba67d18ced1d2e37ac54a8a931e6a2dc44cf8b190bea29fa730cd271d2a2a545498c6919c92d4e7d1868b067a38b45b08a851e8e) (ReplayFast.packedGroup 6 0x259c5d1830d1b713c5e78b8c45197e080c3a881051e9238c457e8ec919ce3a6a6b2ca01179a3a644b38ba31b7205b46118ba7183a27826dcca2b1c520e446808d0b0aca34346768ad11b7228ac71483911a02342c5688d65165e34a466c8cc91ada2f0c6354db99f8a38cc7898d291d2a28a466c8c5f177e32ca673cc4700c2339a5e6ce991402259c5d18a2b1c520e446808ad11b0e3a546b68e331452359462f8b2f179a2daa5d3ca0112ce2e8c5158ad11776302c62f8d87145235b26f1c76d16693d2e5188a2b15a60a6c1168dfe99cf339c69d4a019d32394c5008ba3145638a41c88d011aca2d6c7434c1b9d2a31a47434e539a1a33b474b8b659c6a3a1a6b2ca2b15a22f4c5e48c5e969728ac71483911a02342c6948ef2940334346768bf51d3234346768e051b3a3a5c6f58a2b1c520e446808ad1128a28a44f38b8f194e33645978bc911da317c5008eae939327245a54f179ac2330478b4e998c2e3a6278bc6891e2d3a6674c8d6518d2361c74a4d659d32361c7788fb51d0e30347b48acd1669361e6868a2b1c520e446808cd91a4e361c5974ca38cca165c7a44d8793f228ac5688bd3178e317a598cb3103ce0b2c6a54f17946228ac5698d11198e30440828e009d33308c55d8f551dfa37bc6868ced145638a41c88ad1067a3a6469d8f171e0e26cc4b38d6313aa30a44278d8b160d3c5e5158e2907223bf46f78e991a763584344833d16c21a2c78b8abb18e6308c5f48c0d14622b4413b8ad31496291c6c386890f5a308c6068a3114562b445698bf11822304c6ff8f490a2a225c663829b16522c1c6518d6519b23bc45b28c669b0f361c6888cb51a362c1c7188c0f164238b4729875105523d246628db71d35394e3d68a2b15a230046b28a8b19b238ac5b28ef09b6f22746198db696cb2ddc60f8b349acb28ac71483911a02342c2b28ad1128a35945974e999ac21a243458c2317d230345188a2b15a630545f28e989e2f3c5c5b28fb49d33344465a8d1b1c62303c5918c0105523e726afcc15184630345188a2b15a63c9c7a48aff1d3e019c6af8e990d12174468d8e5296cb3c5c4b38c23181a3bf46f78a311a1a33b474b8deb145638a41c88ad115a631a47838e951366396466c833d032a34ac5a28b65182a30446098d3b1c023d245bb851518363d2a5b2ca2b1c520e446808a3115a22b4c6888d1b1c022cbc11683b516c93c5e77e8def1a1a33b45158e2907222b4460e8f171e0e378c69d8ba71852213c5b24ba797ca30346bc87ad1ac6319278bcf1719b22e9c77e8c1d184630346f78a2b1c520e446dc8d3b17ca2aec5678d610f5a36d454c8d78974f3d2c5d18c23181a28ac71483911a02342c2b28a3115a22b4c5978bd318be2efc5d38cb296cb3dac5834de394562b4413b8a4b148e003c3818de29c7b145460dc29b198d2e9e5d3868b1ac2361c3448c11182638c47a4829b1bc12e9e6118f369b0f28c45158ad30d1635843448d111a3608b47184c23914e25ec7a44db994562b4413b8a4b148e003c22d8de29e2f28ac5688ef11d0e3c5c5838f6b1852358a78bce87109e358a77eca73195635bc6248efd16e2332c6f68ba314562b445e98c5f17923f145df8cc90c6a2f1c7e5816d10f63c5c30b8abb1b720cf46b08b610f5a0c345654c6b9452317a78bca2b15a22eec62f8bd319953e266be8d7494f73f1c4a28a17179223b47574b75973202e403989d51c1126ce54a8a931365319654a8a9317c538b65428a811c592b6e56d89fe994f26b474a8c691f692d164b38a9515262d12768ce9508b23b4264cc59713fd2e4e6cd8fc7026a33646938b9319653b867e389451dc13a2615c8a7697fb331c28a8cde98db2e9451f8a1b1a0a31b41ad87d917f9396e5eb8e3a98db286c51f82b31a49399e6b78c9a9a4334846e84d1b9a222c9465a4c39936a0e446808d0b0aca366c67689e51871325664a8bc71ee62de2677cb4319de280c14d822d1a352cae5958ed91ccd3ef673b88609da7302c7934f9d9c4e31c47ce4b7394362dca536cec90d153db64da83911a022d6c7434ecd97b20d247664fc79a92310a666ca871686333279ccf391f8d3e8e7d18f6c99b73e8c66d4eb39f463aca65ecfa319792c1e5838fc696b73e8c5ad4b2f9f462cba7dfcfa31f7d35667d18d589e6b3e8c79a4f2f9f463cba687cd0f1f8d26ce7d189b29d1b3a347e34d0b9f46342a6fdcfa31bf533a67d18ce89c5f3e8c7174e739f4639ca572cfa315c937d67d18df499af335c7e34be39f462f8a715cfa31c5535be7d18d6e99973e8c6654d5f97ca3a7c03388371abd2d764eb89c116ba2ec476e4f0b96023b2279fcc9b1d8f33646b64c019d8e3002666c59719bd310e7d189b5072234046858c43199a0f1c5a18a871e7e162c55d8bb5091632ec19e8f0b176a2aec666858b091632ec19e83c716862a1c1ba8b4119bd3c2e78584851682337a785cfc71e163cfc5da8abb199a162c2458cbb1ac21a24660833d0d162fa46398a1713d6259c4d88a6d150e2d0c7b38cef14063a3c2588ed31f7a3e4c62e8c0b18da294c07f838f1a32303c608812b05c2396c6008e411d122e8475089d50a76344465a822d1642314c7468c991f4a329c2958dbf1466319466b4c6d999a2d0c6778a03150e360c66f82b9031214546fe4c43965e34a45ad8c429e1b)) (q (ReplayFast.packedGroup 6 0x2c2479c8c2f1a0a264c4278ad51dee34ec27c8c1d1f712c265108a3f161a2c4c66187eb0b1230bc6824b4d95b60e446808cd91a1615945a68b0919663d245974b4d95b60e446808cd91a1615946cd8d27169a353456d83911a022cbc5828b0d162628546158cc3026a2f1c63c8e431ee2185c5818c05189a32d46de8194969b2b6c1c88d011a1615946598b0d1626330c4a289db165d3d265868b13198625147904b0996122aec6b84b0995b60e446808d0b0aca366c6768b0d1626330c4a28f7115762c247a48f39165e2d345fa4b09981205b47778c9116113d264a98c09152a2a4c3c98dcb0f5a35847778be29ae3254c6048b051606185c40c8cb51ae22b3a617c44515a92cc65988b349a9b285456d83911a022c345898cc3128a04d46a68c0515b60e446808b051606185c6178c050d12001c72a8b0918c930be65a8c4d185e2cba6a6cf71179e2b5415d8c7901363eb45974c2f942a2c345898cc3128a04d45e38eab013631e2584cb09160a18d46174b77876a2cd25f8cbd915a931266248e869ad72b6c1c88d011a1615946cd8e609f732f947dc8d6a9df7342c2b28d9b19da3a5c6f589671b3a3bea713cadb072234045ad8fb49b9b373475b4a6994d22a2c6bc4a699a2a2f8c540ca811506375a653c00719f61a244278c65090a2ce25e8cb0d1626330c3f58a3f144a34125a5c48508662ce43d68d1505ca2a246ee4bc599662cbc62fc3b51dc129465878b1518c2316a4eec3190b1e3932698cfc7128a34dc67e8b7f18c139fe65b8d931cfe3392518cd0b0ac9280e5858b1318c53ef67de8cc69e4b25145128eae945728ac79249df9456277a7e0cfc1140536ae5018a2b1b553e0e5158f829ee33dc45014f6f94563dba631ca2b18c536666cc8a0298b7316c5014e179456385a742ca2b1d0928b65158a2c9c3728ac70d4d37945634da6c1cd8314053b6e5158eda9c3328ac70c4a5594562952538ca711405317662e8a0299fb28ac67e4d7380e635ca745c5711dc13afe6088b01083a3afa75bcbcb14463aba787c5cd1e1e1e846b34f7f8b522f5c7bf4eb98fce0d840548eb91d163ada686cf1f19da3b926c9cd931afa35d26f1c9671d2a31a46f18e3299cb28ac7924a03945619c45014cc39456330a655ca85150608a2539ca73195635646724a2b945638a41c88d011a1a2d6c7da89bf145638a41c88d01146234c46868b2f13ba294462f8bcf16d6342c6948bc519922d6c5a58e8702da2f447e28ca714d235843d6833d16c21a2c6388e2710f612147da89d51776332c6f78ad1078e3c541868ee71c9a30a44278acb1b4632fc59a89151c122c1c07c8bf115e22ddc6a68c471e9234ec0338dc8969734345a54c5f945638a41c88d011a1a2d6c7da8ba315a2317c5148b4b1a1b28c469889dd14a234346768e9714562b4419f89451492291c5e58ded144a36247578c4d1b523b9471a89ed1b0d36a66868ced1b51361e6f68c691d2a28c469889dd14a22f2c5e98ca714562b4462f8d8717463d544b38f350d1537b67da8bd3146234c44ee8a51179628ac5688ba3137e317a653cca71bda329c55d8d0d19da31a474a8d871dca28c469889dd14a22f2c5088a2b15a225144f68eae9bdb3a8c55d8a311a6227745288bcb142228ac6868ad1026a37b45188d3113ba29445e58bd314562b445d189bf18bd37b64b38ded1cc2027c5bc4ca7945638a41c88d01165e2d6c6538cd91f6a2e8c5188d3113ba29445158ad1179e328c6b64ca795762daa651ca291736317a507cedf141d27d64fa8eae9d3330340928d1093bb27744df8e9893bb3a645d689dd1bda328c5158e29072234046858565194e33646598a2b15a218ac5268a49138e27226f6cd0d19da3a5c6f58a2b1c520e446808efa99473a644ee8d0d19da3a5c6f58a2b1c520e446808ca31bda308c58c4ded9bda328c6868ced1d322e745fa4b19937e3bee5c78eb31df527d64fa8eaa96e32c645b84ded9bda394c6038e99174228c45158ad3182a399c6888d1b196a0a0441b8dff055235345918b5899473a644df89669bdb37b47298c071d322e840038cfb194630746da4ca39d32328c6f68635173a34346768bf498473a645d68a2b1a1a2b4409a8c4d184639845108b789947328c74c8f9d137e259a7cece991742394c0038cfb1bda301c2708c151f3a00d455a8c290d123a7c7a487511caa35845d68a2b1c520e446808d0d15a225146338cd91abe2cbc32d8e61143a350465f4f9d98e2389c7ce8d4d090235526f6ce991a1a33b46f68e05172e382a733cc151ca6301c65a8e9f0ea23d226f6c9bf1d31394e74c8e53173a28ac7298e991a1a33b471483911bda34ec5cf8e0a9bdb3a646f78d6f189226fc6f64b9d93ba34346768e971bd628ac714839113ce2e6c5ce8b8f1a76329c6f78e6719b1394e74c8e53137e259a729c1251d3234346768e53172e2fd274cce991402259c5d18db9061a3c5a6b2cf591a513c5e5158f171aca35847a58b07067a2d843458a011d32259c5d18db906ea2f340b68c23174e3bf46f78a311c520e44568827715a6292c5238cbf1b4621a41ce8b2505521d445f78e31198a3d245918b211f3a3a6c6db8d3a9e2f359419e8b610d16280474c8967174636e41ba8bcd02da308c5d38efd1bde28c45158e2907222b4413b8ad31496291c78b8e991402) (ReplayFast.packedGroup 6 0x340468585651b3633b47478ed71d0639944ec8e0a93bf2d0c7c98c43147e12c44ef8c5b17ae316471d8c590962277c62d8f93188628fc39e89931cb623bc6824e3b9c7638844da83911a02342c2b28d9b17aa3a0c6218ced0b52382a710ce211dba3cca71dcc590962277c62d8bd71f26310c51f85731c4606f46824e839886275c5d18a3f1f8e3a3c76b8e6498b331645128e83136a0e446808a27165e336262cca251ed9289e5318a2714222a1c74a8c69166a2a2410e858b1f4611d462c4e838962277c62d8e83136a0e446808b6b1c7628945974e3b9f8e12c44ef8c5b17aa310c51f89b50722340468585651b363a0c730896713ae3a3c5d18e1316863e4c5eb8c43147e270476e8f329d072f5c5ea8f93188628fc4da83911a02342c2b28d9b19da3a5c6f58fc718723a3c4fc8a21179e3a0c51089f917aa310c51f8fc71d1e218c71d81309d072de463c8b8f13ae26fc7098e83177236241468eda9e1306244b888f69bb73a5460d8ed118d2376c59a4e3b9e1238ea708ca8918b1387e2c58e1e9c83310c4eb8ba31f8e30e47478e411c0e3b7c7084bb5976a2a1c5a18d611e4e337a5a5ca971c51298e60e8a6316962b6c1c88d011a1615946cd8ced1d2e2c345898cc3128a35ac6398ef7142e3bec5a68fc11c6638d47a48c291d2a2cd466c8cb31b7a1a0c7944ef795b60e446b58c731dee37bc5318b4b1a02342c5898b0d1a522d6c7138fc518922cd47da874d15122af42c58c8708ea3eac7b88c5919f22eec341899f002631347238c711a8a36325a6cd6b14c62d2c56d83911a02342c2b28d9b19da3a5c77d8e35166a2af45448e331d2a33646398c1d161a2c4c6618945169a1d3475b8c291bae1a0c6de8f2119653ade66c8c7315b60e446808d0b0aca366c7708cb31d6e2c446de833c9d6f31cc50b8b0d1626330c4a28eae9df735ac6398b0d1626330c4a28fa11df62d2c56d83911a02342c2b28d9b11da38fc66c8eb71a4d35ae6b58c67183a282a6b5c967161a2c4c6b58dab1ee1363660e8b0d1626330c19f8adb072236345f88d3b00fe3b1a5f8cb0d1626330c19f8bf11b2d33e655f8cf918b135ae5318adb072234046858b4d12ce35ac60e8a6316962b6c1c88d011a1615946cd8ced1d2e2c145818967196a259c62a8c9f0e9a321a64fcfb51ade259c60e8b4b15b60e446808d0b0aca366c5868b13198637bc64f89291a4e2a6c71f8d6d0d06267c0098de71aca391c6388d45185d327e56d83911a02259c64f84751bde342c2b28d9b0e9a2a244df89c1183a2d2c6768b0d1626330c13b8f131aca3ce454d8de50d06267c7238c711e3634ec3818dcf17c22b5265acb3518d238d474a89291a4e162c40c8c0b1d4a35843448cb508ba3ce46b28ee49ad734a45ad8fb5166a1d346434b4d96962b6c1c88d011a1615946cd8ced1d2e2d346b58b651df724a44288efa969b319c60e8a931f532afc6058819190e2b3c5418e2b0d153ed65a58fc512523f2a617cd3b1d8f3c6c79c4c9f96962b6c1c88d011a1615946cd83e9016a327a77bcef71d8d319e56d83911a02342c2b28d9b19da36745318e971bd62a4c54a8b709def2d2c6b78ccb14f63f126b2cb4b15b60e446808d0b0aca366c6768b0d1626330c6b98e051aca3f12701ce031b213ade5318adb0722340468585651b3633b46398bf51dca2cd45448eb71e7211646d38c031e9232ca75bcb0d1626330c4a28de89d8f35bc64d8ec69ac71d347d54a6394c62d2c6b18adb0722340468585651b3633b47028e97159a2da2531cb4b1ac63f1456d83911a02342c2b28d9b19da38145868b131a520b2c5318f711d6e3c4a6b1c76d0d323bee56d83911a023bea75bcb0d1626330c4a283b51d6d2d2e5a58d63161a2c4c77b8f7118ce30bc74a8c691f6a330c6d58c731f522c345898cc30fd62dcc51d8ad49f53318462d8fa91de1358e3b88f389b572c345898cc315aa0d2477c4b4b961a2c4c6338c2f1d2a31a466187eb16963ce46d58c2f1d2a31a47b48e869b572cd46d58f6318e52d2e6178e9518d23a1c4278b4b185e3bc474a8c691d0e2c345898ef71f6a2b6c1c88d011a16330c4a28a270596358c7e58d29076a3f025a5cb350d9e2d2a7b1ca27147e3d8a77bcc2f1d2a31a430b8ef7169a30bc74a8c691d0e3bdc30b8c67161a2c4c5848c731b563da459a4b4d9e722cc44278c2f1d2a31a474386cf16953bde77b8617169a3ce46068c2f1d2a31a45828b031d0e21ec653881919693bde30b8b4d1e723bdc5b58d6b0296319c6178e9518d22b6c1c88d01109e2cbc5a58bd102d22cd277bcc0d185e3a546348adb07223404685856518e63bdc55d8d709def2dac6b58ef7166a052c77884851b962f146de888a969b185c6338c2f1d2a31a45868b13169a2c34589861718ce30bc74a8c6919861fac51f85891a0a28445138d71166a3da46b54b4d98e636ac59a8abd1ae23bde7b48d6a98cf2c345898ad5107a3dc430b8b0d16262b5441e8f71181a31346178b05160632d400384e119f6319c6178e9518d23ed460f8ef1159a2cd2617cb13161a30bc7b88ef715b60e446808b4d19b22c345898c2f1ee231cc6618ad51df2264c5e88b2e9def20f456a4c2f969a31cc51f8adb0722340466c8c9b1ade37bc68585651b362c345898cc30fd6303430b8c2f157635c2617cd271442)))) (q (q (q (ReplayFast.packedGroup 6 0x2bec53c8d59199632f45398d6f1b5e35b45d18c7313ae27ec782cf9317a628947824afb94c635646658cbd14e635bc6d78d6d15f62aac3a68abd19920c4c60e8bb71f8a24a466d8fca976f29cc7738d58991b300c6464daf977e36bc6644d6d9ab235bc539874d1ada2edc7468a7d194a332c56889df14e612146b68bb71d1a356455e8fcd14e5277e7708e3f19363362652c2e51949329e6538d1094f32a1c7904a7d950e35646658cbd14e635bc6b68ad1176e3a344b8858b14fa29e47e589291f8a213c79089de9f9f2fe47e749df94c61d3455e8a8913be1a0c00981b319d62e2c57b8ce917d62bfc55c8bfb97e62fea652cabd184208a45448ceb0d0632946ed4bb795a235645398bb719953ba65318a511dd12ede5438bb712e235f25dbcf211f261d3455e8229151233ac3418f25185230746eb4ee99dd23d9a568cf931ab229cc3a68d6f19962af4664831315a232f46b78a7319962edc5438f931872285c6648ba313622f4c07f809b02163cfc64d8b9b13aa33647078eaf185238fc78a8fcb18f228cc7418a5b1c2a3b6470b4e83946628b470c4ad184522a246758683183a375c6148f24976f2a1c6b78c9b19b2332c50b8ea9199235645398ee71c7d28e67c98c39147228d45db4d6d950e35bc5398ccb1ab235b44ed8cc91b5e2dec79f4d6d999632f46b78f9318e63d6464d8cd91ad936be5e48bc71f8a3f2c0f18f1499ab2a1c7554e499c922d045c08cd49ab332f46ac8b351b5e35bc7788c9b19b13bce5438eac997b259c65e4f11819e15b46ad49e394c633f44f18a6319fa295c7888f7093c736645878f669d6b298c6b68a2b19da349c772858b166a2a243a6821d19b528ae5878b1516952a5e7c98a43152e0a6c65b8a2b17ba3ad26a3cd4716753b3e7c98f891df22cda7afcf93139e24ac5cd8f5e9ac720f47144f6d952e38a2788cb151ecd2aa647b8aa90bbd3ba67478d369b3b33b46ce8ee89d1f280c6304c5f993615946018d2918be32ca649ca2919253f1e6398a43198631cc2c48d0496b730441168d109c83259c60d8d9b1a4d310e5318c0b17d22b646bb85150ea238c46078c00936b30446bb4bfd9a0235d41c849df95121d341728dc6976b0cfc7c94cc38fd63e4a5a1c2771f252a1e4a28f929a8718ac7c94c39826a3e4a677c2051f25289e35b8f9389623e4c62e8a2719de30e46a18a87168611746618a2709623e4c62e8c3918162ed44ef4cc399862ff42588f9318ba30e46a18c0b150e2d0c6b08f2719bd2ff63448bfc944f30e45438b431ece3a34513896709623e4c62e8d43183a302c55d8acf1e6a1a2a6daca8b151a36d2513ca2709623e4c62e8c39181626d41c88d0118862e8c4eb8e410eda2d6c6218a3f1f8e3a3c5e9814f17923c425adcb5b166a3db42c58d629c83289c6218a3f1c823b3c4f18291136a0e446808d0b1a523bca720ce411d9e310c4eb8ba3135a30e46168c37147e3f1c7478a290da6384c73e8dba944f289461c89b5072234045978f6d19b2289a720ce4117a626d41c88d011ada2cbc66c4ecf937e310c4eb8ba3135a16242588f9318ba30e46058c2d186e28fc7e38e8f1d9e2b4451a8e83136a0e446808d0b17a628a46948ef29d073a0c7098cf50ae6023426f85910d3a09346c08a551cfa36fc5278dbb009a29845328acd186a35a46b38e411e1e116c6e881a9172a154c1298dd2972b3b6c5dc4f0f8b9a3e4c61b8c431e1e2e545ab4ecf97462d0c6218589147e3f1c7478d050bae23bc03a8ecf16ba3cca61ccc43168628fc4da83911a02342c2b28d9b19da3a5c6f58a871ece3f1c61c8e8f199a27e45108f73168e333459e8c95199a30e47478a53176228a476289eb13d13b167b98a21188628fc2b98d0513263b145684a53988633347b98a21147e3a0c2b98d051a4a30f44c9882707ee310c2588f9318ba33bc5a18ccd1ee628fc7e38a8715a2337c75d8ec514a62ef460e8b01083a11747d38c40992b259c7b64b479d1a162468285d711de01d42b98ecf168e32545d48b79171e2d747994c95936a0e446808d0b0aca366c6768e971bd630e47478a211d06259c5c78c951ed92e5606b8b951a41397e71a8b309abb0b4c59c8aa51ab92cf67b98a2113f2310c51f89b50722340468585651b3633b474b8deb1f8e30e47478bd3192a2f1c5c789d71d0633d41fb85731d5634146928e61904e299c75d4ccd89623e4c62e8b43136a0e446808d0b0aca366c5438f67188633347308b6b12ce326c6b78def167a397c5e98e831b062c2c62d8b171a760a1429d8d811d1a21946798cdf018214540c48971057239ea72fc9b5072234045978b6a9b03310c51f86131c462f745684d839746310c4eb8b43147e3a3c7e38bd319ea12c47c98c5d150e3d9c6c18cc3149e2c046148d811886275c5d18fc71d1e2f4c7d28ed51cbd36067468cef083a219422e8d80967b26d41c88d0116d6289459749df89623e4c62e8cef1d7d3e4e4da83911a023e4c5128a2113be3e4c51289b50722340459e8a27165e33624efcb2f16d5399623a8e10967b3e4c5128f6c9f273e4c6218a3f167a39945e989df11de2b4476689671ed9277e59e8e6517522ec44ef8f93188628fc6828d25132629845688b551b112cf67c98c43147e15cc6828993167a2b42732ce6516862e947994e659f8e310c51f89b50722) (ReplayFast.packedGroup 6 0x2dac6228ef11736342c2b28cad1eb232dc1c888571bde1c0c6d68be1160d32b660d8c731dce3c846594e3f9c6638fc5e48cad184a3a547198c1b08663bc469d8c731ae629043418b411de9287e6858e9518d22cd450f8e9518d22cd47788ed11a29287e6398a1f1a522cc47e54b639836259c6858e9516c632747198b8d1d2a306c5b18c9d1c663b3c4b38ef1173627544948b6b165e290471f80131c12379c6238de5050a39a43ae8db29bcb35cc6f78cb707212e366398b8d1d2a38cc50b8e3f17923aba5c6cd2912523f2a64ec56d0866078c60f8b8d19392d8e6858e9518d22cd45b18ef11d2a31a47688b3496c734546398a1f1a522cc47e54d159d2a31a459a8ef11a1615945e28b3116d53b4660d89671d2a1db45668c051c653b3e60d89671de23a546348ecf0ee23da459a8ed1180a2b32768ce9518d23b3c7688c1b0ee23da459a8c731de2342c2b28bc516622daa767ce951da238cc6398c1b12ce24a45b58b2f1c7e3e82768cc1b12ce342c74a8ed11a523f2c7678c1b1a163b446948fcb10ca3a54634884f1f3e1eb40af8d1516c62cc2767c9291c653b464328e9518d23b4477888651d2a31a460d89671d9e117460d89671de22e6c4ea84330ada2a2422c8c9d1bca2ecc341899f0026391c6388b8b1e36307c71f8e091bce311c6f78d2d07223dbc63c4ecf966a2b343b68c0d1c653b4650f8b351da22a2460d843312ce3bc45cd89d50ada32746f28683133e004c7238c7117163c6c7cf8e3f1c12379c39e8def07223b3c6c94a1f9836259c7788b9b13aa287c1da8d571c1206f46814d3b9d2a38cc5e48e3f142e297250fca23143e34ea4fbc9f71d5927765a08b391c5e23f44ee8beb15fe2ae25dacee91d19350e6c98f4119c931e65158dc09a772cbc5b54db3957a15b423a8db31cc938f61c38b0b00892dc665b8b1b16752a5654a8a9316e1380650d8d0496b735843448cc114562d6c7008e3d13fd2d0e3bb8dc4939f38a44b389cf196e196450c8a3b1b7e3df45d182b31c1e2f547748d749f27184c62b4d3186922baa62fce331d2a336462f8f129a9705dc4ff4c01981e2fa46058c111801324e5e98d2919253f1e2458b4097ef05dc44b8abb17ee2a2c793868b067a33ac5428e2b078e122c5a08aa315512a165428a8307753cae6398e29148627fc6768d611e562a747e34f2b99ee2aec44b81771e563c7c6c98a251df220f44c98d049f8f30747e3896718c93f1e6768d9b0aca342c6398e2918ee2cec69c8cff1b26326429d82851b2221945108fc7196d2f8e4b380531a962f8a75fc9ff1d7e14545a54f63950e3d8c59a4a879d2e38d47d088ed1dc93d8e50b876d1e263b261da8acd17763aba796cf1f1e422df2769cb37145637046ba858b18e6286c51d8ed3166e259c5ea8a571eda37c46c988a71576162c15c8f2c9da7318c7748b01071e3494626883d1b26302c7698c110d1635846a98ec90d1234446bb8c4315e21af45f383c71bed37c651d8c7314362e8c77c883d138634941598e0e9b0b2e9450a82bb179e2de44e68ec31be236126cbcbd9107a365a661ccc31ec537365438dcc94c7298c6984b7596ea3e4a792cf251f2527d654389f498db330c6364fad950e3eb27bfcf7f1f2535ce6b98f9296e7330c5b94f21950e3c826f8cdf11f2528265438a089e833d047c94b7f950e2dfa527ca87149d3d667ac8f929f873f0c7c949cd939a3e4a58dcb4316352f6e5a18bda95d72bac7c94cff99fe3e4a63bcc771f253be677c8f929f63330c7d84fa394c63e8a6f4ca871bd1336e5318cda9eef2a1c7bb4fbf94c63efa4edca8713b5362e6c58f929b4b36947c94f7d99863df27b7ca631edd3c8e5438f229b9f2d0c6e74f5b9eb63e4a7b5cf6b1f253dee7bd8f929bcf379c7c94fa1950e3e827aecf5d1f25318e5318c629d873b0c7c94c5798ae3e4a704ce091f2537be69d8dee9a332a1c68c4a5d950e2972700ca631c0138c65318e309ddb298c7764dfb94c637ea674ca6319d138be5318e2e9ce7298c7394ae594c62b92712ce251f252dbe5b78dee9a6f298c69b4e159c2a3e4a70ece1d1f25383e7078f9299fb298c67e4c39987231e25a4cd4316912de661c8b7896f72a1c5bd4eaf950e3aba756ca871d59365e5da8d969d572a1c7554dad968636b2656ccef195936fe6618dbe9a0b330c6824a0599862812692ccc31a49340e5138d029f073e0c51d8e289f073e0c6658e289f073e4c5318a8718e63c844b38c1b143628ac67b8e411a4e15945be8dc11eda33946858f8318e6286c6b78e0a9f073d0470e8f831b262ebc5048b3b0536041475781730d4213e46148cc31b7e349461e8c4d1f7a34b26b7ca871f2631cc4f989f11d5a3abc0858da494e7330c5438f9318e6285c5e98ba51a4a05cc1598eab1c1e2ebc4e18ec29e5b14547968f2a97ff2a1c6f44ae79986286c1c78d249af31eb43448d7917fe2b9a665cc39198628842228bc718f231cc1248d24953b11147144a3994c63e4c62a8d311efe280a6fbc48510f637da5d8cf93147631cc50d8ba3088a270476189bd175e2ec451c4afb8cca34ca6acca630b2e19945724def9bde356454e8afa9ab32a1c6ac8afb1862332c5398d6f1b5e3aa46ac8afb199629cc6b78a79150e2a246188daf1f663f2c50e8eaa94f338fc64d8cd89d5328947544afb9996)) (q (ReplayFast.packedGroup 6 0x1a2c19e8d61198239446a883f50ea2334c7508c009c83259c6ba8ce51dd2303c5808b2f172201345998e4110762fa46058f27112e2aec345833d1ca238b43a88e2b1516300266ac589147e36fc2228c4d1f9a2e945e989cd19aa275c7828d751dd20e3c5278ed51f4933562c48a3f1b7e313c4ff8c631aea3ba41c78a67009a293c66a822117762efc7058ced19ee366c5be8f27112e15943a8833d1ca2342c41d8b32935f326c66c4b8993ca342c2b249e59362366c67649b1936227947054b6796ce2e22684cd09135e259c4dd8e2a9d67279c6cd8cec969f3acc5a749e7935e279a61fcb711b89318e66c8c631b26358c63c8c3f19b235d46318d931ac6280c5974c3f98e6298c5974c639b26358c6318d9318f2358c5318f1f187e3b3c6768e971bd635d46368a2b143631e469b8d631a0a34945b98e291afa313c35382b31dd231845d28bd91df22ccc5ea8f41164a36c46c2883b1be227cc6938eb91a962aec44b8d971bfa2eec6454c6398e628fc6318ecf1e623db444b89fe9edb3b3c7988a111ac635d45018f1f19da3db474b8deb1456358c6618d751f121cf44c98b371e8228147e48ee9009a2d145998a89012218e466d4f6d9df238a2631cd0513263be47144a03947e28947d68a0d1a4a06f45338f411dd13d860488f60987f28ec7144c8b9982322a636cd63147e2dcc7148ee917b22f546368f4094c7298c61f8a3d140527665f98b349d2b28fc2c48d049d6b088475a8bf4941b28fc5128d049d0f3a5c71a8e8693cf279c7054c3f94362f2c75581731a4936b651e8d2497c303fc7744b9f973e06bc5f08dac9cbf397c5b389e713ca30fa6e0ca311d2d2d9e5b38deb1d2e3c7c6764b6796ce34041c88a2b1b82283474a89d918c63db42d4844f1eba38dc42788650ee231947cf8cfb08e2367c7b78d4298cb28345b38d01072228ac6e089d918c63d7471b8e950ee221944278f6d089e16a4632854f1b3e3d047b78d929ebb23b47ae49d996ce34041c889d913fa297471b8e951b1e3a545b38d01072228ac6e08d37161631844fe8a5d1c6e213c20e8b0114ae37ac74b8c4b1f3e057c73f8b7f109e3e7c79587ac9b1f31943d6854f109e107443287711b1e2a9460e8b3893b327645d28e2893b328344ec8f0494bb2f244768a5c96cf2d9c6f54a0d9bd628344d988ed1c6e27c46148c731d2a37ac5158dc11aea3a5c6768f2314b23db45318b01083a08b47d3815f0d6630746ae4f239a6e3ba4630844f00a23c8c796879316a239641e38c8e96a3001c51e8f411c3a364c5de8f6f05a62d42506c3911a023a5c6768d9b1a1615925b3cd0b0aca366c6768e9696a304145a849b398e63b8450b8e951bd63e847578e37178e213c74b8ced19ee2df455d82431e2a26cc19e8c1d16cd3a5674a8a0d072235d465b82211c1208847b58bad1e4938266398a171c1128366f58e9719da366c2b28d011a1538267578ead175e2eb407f8ee9017238245068e1c9d2b3c7c6f58ced1d2d28c65188cec9aa3254c7aa8d511b89336666c8ece946328c46cd4dd78e9a2af46eb4ecf9d9e34041c88e9518d2306c4ff82b9183e2cd47788c7312e2273c6f1814b0ee2121442783c713723a426f1cde318353bc660d8d0107223bc474a8c1b12ce34041c88e290eda38cc6ba8a2b13fe28a44f18dc11ede35e2778cf5f1de135e630b8c0d0b2e306c0a582b91b8a34e44278d789453306c4b383491df1307e60d8ecf1a020e444ff8e291aea259c74a856d183e38cc778843314520d246b98cb708b2033c6ee80131a8a34ec15c89670b2e2dc47884d3b9df2278a514cc1b12ce3bc44ea8a2908663a547678d01072238a451589ff183e38cc2b68dc11a6e35d45d18c73157a25c469d8b9117b63e8c60d89671d9e34041c88d751c523a544ff8c1f1c663bc46398bdb12e227545148b990ada0ae40398b751b1638247748b3b18e62e8c51d8a1b1efa0e3c70785f70a5637c4692810b1666278c6268e2509aa14ec6298d5b1ca21dda7d1ccb708b237743418fa319d62d04612837503aa2a8c68f8bb11476286c5b58e0f196627ec08581cd0af22d240c488b118c12f6e61e80cf196e2dd451d8f7d1dd13f365218bdd0c2638725b8cd010722311422e853b16e1307e60d8d01072235d47788a29183e306c242843303c615b455e8b411f9a222c5ed4c1f890a10cc2b689671682222c60f86171be2278a6eecddd156237625edcc1b1d2a31a468083911de23d7c59a856d196e35d44b38d731c66121459c88570c2e2cec5ed89e29ebf32dc4b389cf1ebe31ca7e4cbd91a613b3e74a8ecf1f92309c7194fc99d2a31a460d896718123f2459a8acd1de1309e60d8ecf17e6259c6138e0c97e71d347d5c58b15123eac5f9821d0b162aec7328be9133e2bd47d14ecf9d9e2d8c50f8b9b143e2a2460d843316c63b3c68589671d2a30744948e3308ea12140f18aaf1bba1a0c4cf801303662e2c7e78bfb13ba215c30b8c451836259c6648cff1b26278c1c88e8d163637ba664cef11836259c6648d291eb22c1a664c1e3183612142198a8908ea37740098b8b17f63f3c4cf8683155e2af47738b4115ea33247178bc115fe171c74e8c4d11fa39346158a21187127766398abd16822bd471789dd15fe171c74e4b9b96d62cbc6228c1b12ce3bc45cd8e95183a38fc60d89671382) (ReplayFast.packedGroup 6 0x286c4e68d931ac6342467b89ff179e30e459b8249147634926bacc73139a364c6b18d7513fe2cdc51d8b731dd22f546f849cd99b23b3c4e68f1f19da3a5c6f58c99172227947598d091a4e2cbc5a58cb713fe38a45108c73142a2a7451d8bb1172634145c78c1d0ea2196c2fb88511666381441d8e510c2e2d0a510c9cd1e3e2d2c65b8ecf1a12349c5108a9d1d292d2e76789cd1a122d2c78f8d26969730744328c99169611744ff8e291422270454e8bb115d62ef46208dc5018234e473b8cc69b8b371415c8f34969738a45088c1d08ba32644328b4b1e5e2f8c0038cc79d7e331a5a5cc9914422a7451d8b79175e2eec7618b4b1866380a55bcab719423a8a73ec09b18e5273668489cd18e639f454e8cf71e5a32dc67d8ecf139a31cc7968cb717fe39f44ff8d09153a349c6cd85651a1633dc62689cf1bc22a2423a8e890c2e3c4c5bd8bfc9bc332dc59a8de11dc933ee5fa8de196f635d2796cecf1422342473e8a9d1a4e366c2b2845d1c5228ec4ff8d0b19ee31344e68c731e623cb460387510cb637843448007032a34e467d8e5116661a9c6df809514d2259c15c8f1094d33a5c6f589b1152a2af45348ae71d0d3c467888dc502963d8a573cb231f4129a642782f914d139f66ba89cd18e6342473e838f1c523ba451d8a7314ae2b9c7c18cb69cfb3b3c6848f311a4a28ec7144ba59a323aac77481731b59273664c8ecf147e34247988bd31a9227347148d09153a33dc6a48ba51cfa382c6a48a9d174a28dc73e8967146a30dc7be85651a1233dc68e886518963a5c6f589b11a1631545278c2913da0ed447689f1152a38146e78c0d05f2351a527cecf1aea34247988a4f1e4a32c477449cd9a4a34144078993104e38a45d28fc315d627347658baf01863aac5338eba9cfb3b3c6848cf71362279c51f8f3117a630dc4d689d71e0a384c76f8e7d1d92275c4d689f5179236ec0b4842313ee340a764ce071d9236ec5e488ed1d5d34767678d751362279c51f8d091e622f4c65b8e29174a3e4c7748a4f1a3a08847058e0713ae283a7bececf1a9234247988eb313ca366c6768d271d2e27e454e8bc71bd62de45c789d71e0a3b2c0618e61947e34946828e611d552a5e1da8bf49a13342454b8d931efa31cc6b18e29141a264c77c4d0999b23df455d8b2f183a2a5c6c98c731a1221946a589ff1c52225c65d8cc107ea358c77c8c7718662cec1c48d90952f3df46398a971a1221946a58c0b08ba2d6c5a589ff0d1234e460e89e115e6356a7becabb1efa352c4ff8897183a32ea7becd490d1631e46ba8f7d1a6e2d6c6c98c631936358c5b98c610fb635f47698f3496b7352c6848c0b16b5298e6c98d6314c5326e66c8d931ac6286c63c8f7d14c62cbc59986a71a49342665b8abb1a1231cc6a58c9b1a1631e46ba8d3713b22a24504863908ea0cf464080131b8e02442808a1b1efa2ccc2fb8e0093b3276463c8d371aea326c6858d4b1a1231cc55d8cb716fa259c2c58e1f139e122c19e8cc1166a0fd450d8f7d1c0230f42fb8b330222356c5748c45050a2cec7148b9f059e34325bec9d91e3e33b474b8deb172227947598d4b15762a545be8f55067a34246398a1918f234dc6ba8c9b1a16352c65b86591efa33447004b7d9d2e37ac34c876d171d3df651d8e289c0338046df8f7d1ac61a9c6308d931afa2ccc28a8e5093b3352c6848c7313b627646768b7d1e6e1a2c79a8c9b1a9634246398cb713b627646768b7d1e6e0cf41218d0b139e122c5f98b3518e637a450b8d7516f63a4c31a8b81166617dc3538dbf147638a24ecccb71a1231cc6ba8b7b17ea3b944e789d8993733646848c73196e326c2b28d291b3633b46ba8be119b232dc64d8d291aea15946848c7313b632cc6cd8ced139e2dec7728b1f1dce2cd25f0cbf516f7285c5bd8221175e3ab47ad8be09a13352c6848d0b152e315c65b8abb0b123584344833d19d61a2c6388d491c523f344ff8897189e27fc54b8d631b26302c5a58ce50c2e14ec6088be71885313e5028c77189e2cec542828517ee3f24605853b16953f266c98fc912ce38ac6728a910ba23cea684ccd918ae32dc3458d091a92326c6948e29144a38b45d28fcd13a6123c7828a4f1dbe3862716ccd91c5a33642b28d9b19da326c6948cb7157635246168c211d6a38a45128f93149e3ba46ba4e2d8aca366c6768e971bd6326c6948cb7166a2d147ac8f0698af2aec60e8cbb112e27fa504cabb0c7232ec44b89fe9f272f747c94ae794362b9c6928e011dd205cc5048c570b3a3ab2728c4d5107639425adc45d16b5334644b8d7c969727fc6638d110a2a30445a54f559eaa387c7434b2391da2fd266ac5271a052c7e6f48f129e4f304c57f85c708ba2ab254bce291d9e284465b8a9713fe318c4538c0b1e4e1a2c6b08b1f19b228fc2c48cd51a0a286c5128a05189e31dc7e689ff1a6233945de8b23165e2cec1428bf719a12c7e4b38f34952f3cc466a8e949423318c116829b1695335666c8ecf13fe318c6268cd51422289454b8c0f16022c7c5978f3117d2302c793868b198238b41fa8da11c56259c15c848b187d335666c8445189a3f342c489ff147e318c6df8c4f19aa390466c8ecf19aa162451f8dbf189e11146268fcd13fe318c54b8d751dd22cbc78f804d1666349c41d84ab16e2302c79388971576))) (q (q (ReplayFast.packedGroup 6 0x2f965f28b2f19fa2c3c70f858b17ca2cbc4b38d0b0aca3c847458cb3181221ec59f8635067a35845b08e4b0f5a0f1c1868f0d159632fc5928af11e31387e70f833d0b162aec2458c5096532c945948cbe9c3f2aec5538e1e97cb2f945978c0b12ce39cc1e38d610f5a0cf46758b610b162aec4eb8ba31a1615947bb887b090a39246598bbf1e422a8a7bbcc0b12ce39cc19e858b1576122c66c8c50954728947828eab13f630c41144e49861a32fc4348aca98a30f1c675896713ae2e8c6288f0513f60eec1148b271546392266ccd0b0aca366c6768dc11eee3362739c58b15763d92560cd0b0aca366c6934e3d958238f2780c81918e6342c5978f210aca0f1c55d8f01067a33ac5b0868b1816162c659830d06ea370c7398afb1c5d33665438b349603342c58089af1ece34a466c8d2b15b233f45878aa71bea3d9a695ccd91a162c044d78d291ece15946398a891a562b7c67e8d9b19da3cdc7df899f0d1633846b74f379a1615946cd8ced18e63cdc6598baf1dc134ae66c8a8918e6342c58089af1a523d9c2b28d2b1a1626bc6948f671032342c2b28f6718162a246398abf190e18e423a850108522b3c6678fa9067a30a45468a8f16c23b846d18cb29a57366c5878ced1a56313454a8c2916463a1c604879b1b5a1a9c66f8b6f112e3d826d6ca8918e6285c6d68a711a322efc5028cb3187a3e6a695cd0b0aca366c67689af1a522ebc54a4df59a1615946cd8ced19fa2afc5128df51d0e30243cd8d2b1ac232046a987ad00262a0461485a71de63bd47d88d2514ce3e4c5384df5944a2f245918eae9dd7302c55f8c1d159d2a065408eeb1be92b6640c8ad91e6a1a2a56ccc0b157e18e45674ce198522c8c6708e869adf342c2b28ee11966090c5c18fa11d0d2ebe5918e871a563cd43454a9598e6285c54a8a71147a3abc5d78bf51ade387266ccd0b160226bc69485651dc633646cd8ced15b231346618a9714ae31ca56ccb011ece2d9c55d8d0b1dc615946cd8ced15b23d5479a868a94af288c54a8a7114ae36644e88bf49b33366451e8eaf1d5a042c6d24a9581fe3ab266ccd0b0aca33646cd8cec99b32c045b38f6719b231cc5a28d0b135e34a454a8d0315993b8e5b38a931dc5340e0b48c72959b288c5b38c0b17ea2b341da8b8f138a340a66cc81916ce342c2b28d9b1e6e33b466c4b4596ce275c4e98b4499ab274c50b8bf5159a0ed466a8b8e9e6f3cdc79a868a99b3342c2b28a9519b22fd25f2c433190d305660a812517ca3eec0034b019a1615945808cbb1602276c7608df70e9a3eaa65dcd9b1a4e2fcc2c58abb12ce2cbc67e8b0f19be31345d18cbb167e0cf41e384851f8d32ee53d8c7313ae307465d82b9067a33ac78283c713f6393462fcaa3045129ee5978d0b0aca366c6768a7b18be2cd2760ca2f189a3b047818c4d1f2d3c0e1e38f031ac21a2419e8ceb0d16162c6058abb1be638bc5548aa31f8d2aa66f98aa91e122bb44da8e309f2f3c0c6b086890f5a3e5c68585651b3633b44b38f63165d3b0668585651b36349a77fceff1902004c52049db93b63b045808cc11475276e67e8f329d1737045978d0b0aca366c6768a7b1d162cd2660cc4d1e061a2c19e8ceb1982342c2b283c70b162aec57d8b2f13b637ec6e18f2117892c06580874d1a1615946cd8fab1a4d2c066858565160232a46a48d0b0aca366c5978ba51a4d2c066cd8b011a4d3e5e43d84851f2d37de68585651b36349a580c58b16022cfc6a983c71bee2c3c67e82b919bd2c0655d8b0f19fa259c5808d0b0aca366c6768e9712ce2cbc53d8e8b16692c066398d2518ee34c466f8def177a2f740bb8d991c3e2c042e88a6c98bf162c55d8e9712ce342c2b2876d18be2da47b28cd9078e0cf41ba8fc69d173ddc6018c5f1d1632ca53dcd0b0aca366c6768e971c6a29ec7834ca992ce31cc51d8abb1816162c7608a2f18ee34c46f78bbd183a32a4345833d1ac233ac34483c71be63efc7178d111aee310c28a86bd1e1638c2760c96718e6275c5d18b2f18e63c147428b4f1d8128ee68585651b36349a6a4cb2f1a92259c51d8a729f2f303430b88191f2d2bfe57f8c13181a185c3328aac9eef2d9c5668ad916d12e962c58c0b1576285c1e388191eca1a2c19e8cc11a6633ac66b89db1bf62e946e18bbf178b0c3465949db9576162c6058f65067a0f1c7e3837513b632ca680cd31171d2ab62e38aac9b8334046e04a319a0228c47834a9597122a5266cccd91a022f12709cb4f1c252cbe6808b2f19b13b3e7bb8ece9db32e2476c4edf969e3b7a76bcb4f1dad3b2e5a78eca9bdf27346f74d0b9a02342a693cd271d9d2dbe4e68b6e971f2d3c5c48b8e996732cc66c4e07969e2e247034ad997122d3c3b68ad89ecf34047678d0b0aca366c6934ad98d322e3a77acef51d1a2b647b34b0f961e2c547b84e879a02342c2b28e871b3633b256fcd37162a2b7c6304c15982a3a62739c75100b632fa737ce6f078e0c4c1ba8dc3168239ca692ccfd1e65286e50d8ba319fa3ccc51d8d2505660e3c5388bd517ba383c4e18ec29e4f19947934b899a022e225a7cb4f1a0334044e6c3911d9e27346c98cf71ac628fc6848f311a0a264c77c8e2899ef3b3c67b89b113ce31cc4e68c7914c635d450d8d931ac634245b38b8f13fe3c7c69349ff979e05fc61c4cf798e6) (ReplayFast.packedGroup 6 0x31747908d19137e25246598c611872301431a805b164e2c945948c4d1caa37f24fccbc7143a3aac4fc8bf513de27b44f88a43178e287475589f91e4234647078fc3129230e451a8e151c362e245954e1b9db6386a707c9f91cfa042c7078c38948731cc5218fc31c263b7c7408e1d156e143451a8b791d4e30e24fdc9fb0c2e32746928b671a16324c70f8b2f178e287475589671466290c4eb89f91db2384c7408fc31dbe26b42b28ecf1a0228d455b8a311661340650e8bc71a0230e45ee8ea70a1a38624fdcd0b1926387c5978bc7143a3aac69289671466275c7e18ed91dbe290c4fc8e130aca366c4fd892919da3a5c7678dc116d21d3470e89ed18ee143451a8b94956f38744f6850d17293b666858c931c3e2cbc5e38a1d1d5634944b38a3313ae042c7e149bf965e3c846858c931c3e2f1c4fc8a1d1d56349451989d71f8625244df8c39146a385476c8edb1a32290c2b28d9b19da3a5c7678ab713e2388c70d4a33943a2f1c4fc8c731cfa042c61c89bd1c1f28cc7074d259a4a342c2b28b2f147a387c6cd8ced1d9e284c5fa8221152e2c1a509c9671c3e2cbc5098c7313ae3b2a509cd251a1615945978a3d1c3e366c6768ecf1426387c5978c1d12ce275c51e8bc7143a3aac4fc8f051e6620d47b78fb1160d284e5fa8221160e3dbc7994a979ede3cca60ecb2f1c3e2f1c50e8eab1a1615947908cb31b3633b4767810b183a2a5c70f8b2f147a2f1c50e8eab183a342c2b28d9b19da30c47678c2913f2324c4b38313059626f47078a131cbe3b9c30b8635166a2ce41e38f070f5a057c44582211cda39c460c8afb1cde393c57c8d0f156207243a585349cbf2cbc70f8bc7143a3aac4b389290626307468585651b3633b474b8c311cbe38d43a68a41157a0dd4341899f19d62d0457d8dc31dd92a5e54b8a0b1dc528f651e8a71183a282a538cb671c3e3b8c16581e7171d340650e8bc716f2340251ec967147a275c70f8b2f143a2f1c6858c9314e228fc3a68abd1d0a28bc7e189fb0ada11d4708868319d233ac4b88c5f168133a66748b0f088a31da742cd0b147e259c51e8e1f165e28744fc8c931d0931de23a8abd1c221a0c67581b3145e2a2461c8c77185637bc6f983bb0a7635645728aef14ed28fe70f8b2f147a259c4eb8a1d178e27e4782810b1d553a164eb8e85147e384a538ce1f165e259c51e89d714e22cbc70f8967147a275c7658967165e28f468585651e4232cc6038cd91c3e2f1c68c8a1d1d56366c67689f91926275c04d810b1872383c60e8b31137e31345228f071c363ba430b8f591db62ee47468bbd194d29c67658d0b1c3e28745e38eab12ce275c4fc8c931a3229c4522810b1c1d38764f88e1917ba38726e0ce1f1a1615947678dc112522da471a8b769d9728745e389f91e0a3b2c76b80c31c2e11147304a3d9c3e2cbc6858c93147a3d9c7b48f671a1615946e08e1f165e324c4ea89671252387a4eacb691c6a259c4ea8a1d15121d346398bc713f23b3c7558f211852088473e810b196630e47078c0706ea30745198dd7160e3ccc341899f1e4e2b7c5a08eec947b31cc50e8bc712ce27e47558d19021629c44de8a3d1c1d3da630b8f689dcf31cc68585651e423b9c6594f6792ce2cbc7b38e1f12ce2cbc6e08d0b0aca366c67689291cbe30346398a1d178e27e46498ecf1d563c8468c8e7d021632cc61c8635183a0d3c59889bd137e27046268c151e0e383c6f78aff044227c45198dcf19ae2f7c7744f6799fa387c6398a1d178e27e46858c931d5639f40858c39137a383c5198f329cbf397c5b44e1f9c3e3d9c5808a231a1626bc6948aa71a1615946cd8ced135e34a46058eeb18162afc5738e870f362eb46a988191cad3bae7758a251e8d2a9e67e8b0f154e37d2511cb0116ce342c70f89af1a523d9c6498ee3168a288c68585651b3633b454b8eaf1d5a2eec5df8c3119663d945118a971d5e2eac5dd8ead19aa2fd47bd801b1b493d9655d82431eca1a2c715833c9e8f0cf46758b610d16342c2b28d9b19da2afc5e48e870f36354c6148eaf1d5a2efc6188cb304863d1a5e4cbc916463aba775c8191dd52eb650b8c290b4e3abc7568bad01fe2fd46588f6b176938ae5b08ceb1e8f3d1c6558e2a9b4b042c7074b019a16387c4d78d291ece2c042b28c73142e3c846d28d0b135e34a46498c0b17d2302c6398f21142e2aec68585651b3632cc6768243152e3e847578ead1d0e2fd45d58c31021603fc4e88f7b1c1e297c60e8a511d4a1a2c19e8d611032185c6998ceb0f5a36d46a88e2f1c562bbc6894be997d23b8a6d2cd9b19da32cc6018be91dc62a5c7578ead17ea042c07f89d11ef629c452f8da495032e0c3cd8d539ac232046a987ad00262a025f4ca8918e63c8450b8abb17d2342c2b28d9b196633b41218ae71d0e2e0c3cd868b067a35846408d5316c233ac3d68013150230a47568c311e8e38ac5418d131b862c9c7188c0f16422d4a70fcb011c3e2b045f98be49c3f2c04685856518e6387c780821d0e9a2a2477f8b2f1e4232cc6018c8d1b4e358464082d10026116471e4f0198e6259c7808caf189a286a657cf011a1615946398b2f1e4232cc6018a171b3633b45878c5d0b162aec657868b067a2d841868375197e2c947b88c6101fe3ab46148f15150e29ec60b8eec9c3f342c2b28d9b1a4d)) (q (ReplayFast.packedGroup 4 0x30e44de8e7d19fe28b47654bf39a16027c6494d0b9a162fcc4d7863914152fce4d78bf31a1526be4d78ee312ce2a244d78bd319262f646f84ee39b9a3b8a685cd0b0aca366c6934a89935e2a2468585651b36349a544ca89168a3b5c55f8a251a1615946cd8ced17923d1c6048e86957f2afc5448b451dae31cc5128d0b0aca366c6768c931f5a2f245fa8e871efe2e0c74782430a1a32ca55fced7168a342c2b28d9b19da2afc6108c93179628947578bf50442367477a4b4597e63b5e76b8a8918e62d144b38ba31e093b5e6e68ee29e0b31cc7828ed71c2d2a265448abb157e285c6498bcb1a1615947908eaf196630a46cd8c03048633b45738a811d0d2a2655d821d0b161d345448a1719262f2c68585651e423abc6598c291806341a55dcabb1dc637366498d0b0aca37346cd8cec945b324c5168f331472381a55dc58b1576122c50b8c931796315468585651f5a3c847578c31185232cc6018eef067a32045b08e4b078e0dd465f8fc71c9a37e4596875d1d792f666498bd9107a34c466189671dc53a3e7478d36935f342c69489ae9927342c2b28c931c3e2cbc5e38a1d1d9e3aac6cd8ced1a4a27e44b38a3313ae3b2c70f8d251a16324c51e8b2f0aca3b3c5e38a1d1d56366c67689f912ce27ec5878cfd19be0ae451989d71f86) (ReplayFast.packedGroup 1 0x6858b2f143a324c5e78b671f5a2e3c5f98b789f5b342c5978a1d19262f3c5f98fad13ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2201040080049000000100020440040000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2201040080049000000100020440040000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b45 : plus l z d 45 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 45 = true ↔ _s 44 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 44 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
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
  have b79 : plus l z d 79 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ _s 14 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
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
  have b96 : plus l z d 96 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 96 = true ↔ _s 31 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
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
  exact peel_all [9,34,58,66,90,102,106,113,128,156,159,162,175,186,192,201,205] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b45,b51,b53,b56,b64,b78,b79,b81,b87,b93,b96,b100,b102]) rfl
