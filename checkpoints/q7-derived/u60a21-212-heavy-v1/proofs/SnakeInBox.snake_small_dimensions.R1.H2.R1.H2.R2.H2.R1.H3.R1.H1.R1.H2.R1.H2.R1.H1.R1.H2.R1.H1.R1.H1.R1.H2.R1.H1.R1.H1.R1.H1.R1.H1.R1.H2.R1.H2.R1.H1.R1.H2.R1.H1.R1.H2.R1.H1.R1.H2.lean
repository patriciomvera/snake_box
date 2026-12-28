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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 53331750395921)) (leaf 123705863954577)) (.fork (leaf 461496689413) (leaf 134702322065461))) (.fork (.fork (leaf 4292893) (leaf 4391281)) (.fork (leaf 130) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 61029271330831)) (leaf 139105067163771)) (.fork (leaf 31339638497305) (leaf 66528440148023))) (.fork (.fork (leaf 49796268086) (leaf 62128917192783)) (.fork (leaf 54303183) (leaf 139103322218709))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 138005018534011)) (leaf 123709622509769)) (.fork (leaf 58384725) (leaf 95119232573485))) (.fork (.fork (leaf 4587983) (leaf 57731139264581)) (.fork (leaf 68727329169461) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 54499815)) (leaf 31339772813337)) (.fork (leaf 76425118900227) (leaf 26941189365801))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 66528306044981)) (.fork (leaf 140204578857083) (leaf 22541666164743))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 577)) (leaf 58384685)) (.fork (leaf 4587981) (leaf 13745036271623))) (.fork (.fork (leaf 42334217805837) (leaf 476799378221)) (.fork (leaf 4432411) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 1158785629363652716749034913876)) (leaf 56138415)) (.fork (leaf 123709085556881) (leaf 226))) (.fork (.fork (leaf 4440533) (leaf 4440451)) (.fork (leaf 68725718556749) (leaf 57990033))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 1010224360840251973481320742936)) (leaf 4210959)) (.fork (leaf 141304358969569) (leaf 4587991))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 53002939)) (.fork (leaf 138004481663099) (leaf 133605898084451)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 585)) (leaf 4301323)) (.fork (leaf 53959077) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 4243837) (leaf 127005875364007)) (.fork (leaf 87420906365063) (leaf 114912724066501))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 136904835915945)) (leaf 120407194820635)) (.fork (leaf 58203051) (leaf 139105066262651))) (.fork (.fork (leaf 58384681) (leaf 56351433)) (.fork (leaf 4506001) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 120406926254107)) (leaf 599)) (.fork (leaf 4432411) (leaf 4505987))) (.fork (.fork (leaf 4407791) (leaf 53746059)) (.fork (leaf 54494462076) (leaf 56154801))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 4260209)) (leaf 931005867666333555936184696888)) (.fork (leaf 50601672770) (leaf 4555189))) (.fork (.fork (leaf 43756789853) (leaf 742796666782183246296282071052)) (.fork (leaf 56531679) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 106115288703129)) (leaf 139104127393965)) (.fork (leaf 100617059360903) (leaf 136905775440055))) (.fork (.fork (leaf 54663675) (leaf 56498907)) (.fork (leaf 911196408632676376074215096368) (leaf 46574649350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(monoC true 21 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 990414902064898750246649167888)) (leaf 629)) (.fork (leaf 99515801968661) (leaf 139104127590573))) (.fork (.fork (leaf 141304224686273) (leaf 440690401997)) (.fork (leaf 4424149) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 99517815234611)) (leaf 74225826193411)) (.fork (leaf 110511187435657) (leaf 69825498701903))) (.fork (.fork (leaf 53565813) (leaf 58384695)) (.fork (leaf 4391267) (leaf 53286355050))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4268551)) (leaf 131407143362735)) (.fork (leaf 58022805) (leaf 141304358985967))) (.fork (.fork (leaf 122) (leaf 4456919)) (.fork (leaf 122606352326811) (leaf 139105067032699)))) (.fork (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 4407779)) (leaf 55433817)) (.fork (leaf 30238247673863) (leaf 68725987057749))) (.fork (.fork (leaf 105014032031895) (leaf 106115288703145)) (.fork (leaf 1005271996146377638875499642902) (leaf 469148033815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(endC h 26 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 53332287348821)) (leaf 955748349207967563039883952259)) (.fork (leaf 113811198697607) (leaf 4243813))) (.fork (.fork (leaf 4563499) (leaf 1064700371882249584611865968782)) (.fork (leaf 4243835) (leaf 95118829920301)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 53332555702301)) (leaf 4555235)) (.fork (leaf 123709890896077) (leaf 4440499))) (.fork (.fork (leaf 134702591025205) (leaf 4506087)) (.fork (leaf 58186665) (leaf 131403384938543))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4440501)) (leaf 140200686117039)) (.fork (leaf 95115071037453) (leaf 4440549))) (.fork (.fork (leaf 476933612333) (leaf 4276563)) (.fork (leaf 123709622493385) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 7129)) (leaf 106114751766697)) (.fork (leaf 105015642808479) (leaf 4292961))) (.fork (.fork (leaf 4374801) (leaf 136903762043081)) (.fork (leaf 40669405231) (leaf 4243741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 56875785)) (leaf 121510330736837)) (.fork (leaf 68725718556701) (leaf 51129237069837))) (.fork (.fork (leaf 67627952005219) (leaf 136904835915977)) (.fork (leaf 665) (leaf 138004750229731)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 110512261243017)) (leaf 671)) (.fork (leaf 1158785629363652716749034520660) (leaf 124808731320451))) (.fork (.fork (leaf 55614063) (leaf 4276579)) (.fork (leaf 4587977) (leaf 4522453))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 141302345474265)) (leaf 134705544077493)) (.fork (leaf 45636067449) (leaf 54319569))) (.fork (.fork (leaf 450892194535) (leaf 467805692693)) (.fork (leaf 55401045) (leaf 4473337)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 56924943)) (leaf 4407803)) (.fork (leaf 583) (leaf 53614971))) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 4407751)) (.fork (leaf 4440573) (leaf 53221707))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 30239724216359)) (leaf 4588001)) (.fork (leaf 4473239) (leaf 437737251523))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 54335955)) (.fork (leaf 4276533) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 125909316690019)) (leaf 112707257376845)) (.fork (leaf 120406926319643) (leaf 133606166782051))) (.fork (.fork (leaf 136901614280873) (leaf 138005152948451)) (.fork (leaf 29140078370853) (leaf 443375084243))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 1064700371882249584611597336622)) (leaf 4399639)) (.fork (leaf 53008689) (leaf 53328528777233))) (.fork (.fork (leaf 123708011454609) (leaf 14844413698051)) (.fork (leaf 114912858284177) (leaf 140203773255855)))) (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 53975463)) (leaf 125909315919971)) (.fork (leaf 16079734143533146123) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 58384665) (leaf 54483429)) (.fork (leaf 56171187) (leaf 72019286745091))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(monoC true 10 3 (by decide))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 1049843277800703140339202981928)) (leaf 822024830477183337389646970892)) (.fork (leaf 990414902064898750246514917392) (leaf 4260217))) (.fork (.fork (leaf 56367819) (leaf 38655893521)) (.fork (leaf 455456154355) (leaf 7147429601283)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 56515293)) (leaf 455590388467)) (.fork (leaf 4506031) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 22541129293831) (leaf 100615582834823)) (.fork (leaf 137997233119347) (leaf 140202833862863))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 140202699514015)) (leaf 55056939)) (.fork (leaf 127007083520135) (leaf 4473271))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320841240) (leaf 802244385921482852506127581188)))) (.fork (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 841863304062557166928214392852)) (leaf 1178595087991454503742496538716)) (.fork (leaf 935920755438411884356153589818) (leaf 56695539))) (.fork (.fork (leaf 62125695672361) (leaf 57826173)) (.fork (leaf 114912455172233) (leaf 673482905652448238364382052364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 58219437)) (leaf 53332555767885)) (.fork (leaf 124802288099427) (leaf 466194883345))) (.fork (.fork (leaf 28039358603267) (leaf 57269049)) (.fork (leaf 841863304062539150880236142612) (leaf 58384687)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 57629541)) (leaf 4325755)) (.fork (leaf 128106594902153) (leaf 139104933028021))) (.fork (.fork (leaf 4506083) (leaf 4522493)) (.fork (leaf 135805189939383) (leaf 911196409186092210183895384112))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 125908377215173)) (leaf 4473241)) (.fork (leaf 4276565) (leaf 4227453))) (.fork (.fork (leaf 62127843418129) (leaf 55024167)) (.fork (leaf 57449295) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 931005867666333557036501762104)) (leaf 106113677910169)) (.fork (leaf 4538777) (leaf 62129722662957))) (.fork (.fork (leaf 130307497500845) (leaf 141303956119745)) (.fork (leaf 98416693764227) (leaf 119311307448473))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(monoC true 26 8 (by decide)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 4407755)) (leaf 4522491)) (.fork (leaf 106113677861009) (leaf 4276531))) (.fork (.fork (leaf 110511187370119) (leaf 141304358985919)) (.fork (leaf 101716973658265) (leaf 4489647)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4292877)) (leaf 136901614280857)) (.fork (leaf 58384693) (leaf 4473299))) (.fork (.fork (leaf 53017886822) (leaf 56711925)) (.fork (leaf 99509627953173) (leaf 846815668756377456688769843222))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 106115557138605)) (leaf 111610833232003)) (.fork (leaf 68727060930605) (leaf 56335047))) (.fork (.fork (leaf 129207851573347) (leaf 4227441)) (.fork (leaf 940910596906454227163330347068) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 138003542139035)) (leaf 72018749874179)) (.fork (leaf 99517816021045) (leaf 66524816023605))) (.fork (.fork (leaf 42334217707533) (leaf 37933755179011)) (.fork (leaf 1143928535060736335292688089166) (leaf 625))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 649)) (leaf 133605897429091)) (.fork (leaf 141304358985951) (leaf 4456873))) (.fork (.fork (leaf 4489723) (leaf 5218911)) (.fork (leaf 4325725) (leaf 4211039)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 29139004465157)) (leaf 91819355463811)) (.fork (leaf 4456905) (leaf 112705109844037))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 69827109511255)) (.fork (leaf 645) (leaf 45099130993))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 88521357615247)) (leaf 127005875314855)) (.fork (leaf 1079557465668652625655670014100) (leaf 84122371432583))) (.fork (.fork (leaf 53926305) (leaf 117110136316053)) (.fork (leaf 4424161) (leaf 78624276406403)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 657)) (leaf 463241732871)) (.fork (leaf 11545476112387) (leaf 4465183))) (.fork (.fork (leaf 4276601) (leaf 133)) (.fork (leaf 105015105675311) (leaf 4227369))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4358443)) (leaf 436126442177)) (.fork (leaf 48051224604) (leaf 4342033))) (.fork (.fork (leaf 16079800114231795843) (leaf 123705863905425)) (.fork (leaf 52883652708) (leaf 127004935774343)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 51129505521691)) (leaf 4473301)) (.fork (leaf 68727597867061) (leaf 4407687))) (.fork (.fork (leaf 88521357598865) (leaf 1158778375661147563935220793428)) (.fork (leaf 54876693) (leaf 55630449))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 643)) (leaf 1109271653573455062324326301760)) (.fork (leaf 96214716899371) (leaf 54628696190))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 62129722466349)) (.fork (leaf 141304358772929) (leaf 124807791796355)))) (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 95115071037483)) (leaf 866625127531766708720460480542)) (.fork (leaf 48856629288) (leaf 4407683))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 44025258081)) (.fork (leaf 639) (leaf 4424089))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(monoC true 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 891386950410702958152473182248)) (leaf 136904835801289)) (.fork (leaf 4489679) (leaf 4424081))) (.fork (.fork (leaf 4260137) (leaf 119311441764553)) (.fork (leaf 55530505150469) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 4465183)) (leaf 452368769771)) (.fork (leaf 53332555767837) (leaf 38521659407))) (.fork (.fork (leaf 138003407790235) (leaf 43085619283)) (.fork (leaf 141304358985975) (leaf 1163730740281207899548793618518))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 5021876)) (leaf 445254361817)) (.fork (leaf 688339998553290462583100424198) (leaf 55417431))) (.fork (.fork (leaf 128108608430249) (leaf 58384727)) (.fork (leaf 1129071441495703231432567619656) (leaf 57809787)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 4260201)) (leaf 4227357)) (.fork (leaf 931005867408065628105368862776) (leaf 96216999387271))) (.fork (.fork (leaf 7194383321030331514884) (leaf 138004481728683)) (.fork (leaf 965653078595662189055595044870) (leaf 87421577420827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 64328745918563)) (leaf 87421443301511)) (.fork (leaf 4530727) (leaf 62129856700463))) (.fork (.fork (leaf 57285435) (leaf 43488321625)) (.fork (leaf 473846227747) (leaf 140200686117023)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 66528305913909)) (leaf 140204444672231)) (.fork (leaf 95117218521101) (leaf 452637237995))) (.fork (.fork (leaf 42682916941) (leaf 133606032564323)) (.fork (leaf 464718308107) (leaf 127007486189767))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 53331750412305)) (leaf 99513654485013)) (.fork (leaf 443643552467) (leaf 125906229502117))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 141304358969537)) (.fork (leaf 434515632827) (leaf 58384753)))) (.fork (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4276581)) (leaf 4268551)) (.fork (leaf 83022322917507) (leaf 123708011454623))) (.fork (.fork (leaf 53205321) (leaf 136904835899593)) (.fork (leaf 127008023060679) (leaf 130306155323469))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 139104664461493)) (leaf 114912724066449)) (.fork (leaf 53795217) (leaf 64328208916533))) (.fork (.fork (leaf 51809779796) (leaf 62128917192781)) (.fork (leaf 1223161534459014884902752075886) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 737863646672391243276268879882)) (leaf 4210991)) (.fork (leaf 29138736029701) (leaf 4243755))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 68725987057741)) (.fork (leaf 138005018599603) (leaf 62127843434573))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 128107668906183)) (leaf 85214231765019)) (.fork (leaf 57105189) (leaf 57252663))) (.fork (.fork (leaf 4440523) (leaf 5021748)) (.fork (leaf 72019286728707) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 473711993635)) (leaf 4522465)) (.fork (leaf 655) (leaf 455858856691))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 931005867666333557036501631032)) (.fork (leaf 45501833335) (leaf 4440571))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 72018481422339)) (leaf 469282267927)) (.fork (leaf 1247920940039705221736103870584) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 141302345441441) (leaf 4538755)) (.fork (leaf 123710025162959) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1105924)) (leaf 53332690051153)) (.fork (leaf 141303956250817) (leaf 467671458581))) (.fork (.fork (leaf 107211712913411) (leaf 110512261177481)) (.fork (leaf 58384717) (leaf 1138976170440675999679115264076))))) (.fork (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4440525)) (leaf 1049843277800734667185996464168)) (.fork (leaf 53823291506) (leaf 440556167885))) (.fork (.fork (leaf 4571585) (leaf 681)) (.fork (leaf 5014110) (leaf 85222151577731)))) (.fork (.fork (.fork (.fork (leaf 470893077275) (leaf 58384767)) (leaf 435857973953)) (.fork (leaf 4424105) (leaf 4211043))) (.fork (.fork (leaf 4473321) (leaf 4227421)) (.fork (leaf 1138976170883411369896697167948) (leaf 445120127705))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(endC h 62 true (by decide))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 127005338443943)) (leaf 106114751766673)) (.fork (leaf 106115691372719) (leaf 91818415939715))) (.fork (.fork (leaf 69826438094895) (leaf 122606218076311)) (.fork (leaf 4555177) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 138005287166179)) (leaf 95115071070253)) (.fork (leaf 122609976598687) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 55531042021381) (leaf 475322802985)) (.fork (leaf 4407759) (leaf 52642485))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 97318389293101)) (leaf 138004616012003)) (.fork (leaf 44) (leaf 4243757))) (.fork (.fork (leaf 66527500640313) (leaf 990414902064898750246649135120)) (.fork (leaf 4538783) (leaf 132506789388489)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 123709085573321)) (leaf 53582199)) (.fork (leaf 138004481728715) (leaf 119311039013063))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4555183)) (.fork (leaf 124808194449539) (leaf 97318390276241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4563499)) (leaf 130304007577645)) (.fork (leaf 136905641205941) (leaf 97318524526737))) (.fork (.fork (leaf 42145980485) (leaf 96218744414255)) (.fork (leaf 48933703852101) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 135805726941411)) (leaf 26939175854089)) (.fork (leaf 137997098901619) (leaf 140204578791547))) (.fork (.fork (leaf 69827243728991) (leaf 4473289)) (.fork (leaf 569) (leaf 76424849481731))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 26940249612297)) (leaf 653)) (.fork (leaf 4407767) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 48453926946) (leaf 18143888220177)) (.fork (leaf 4227373) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 4227381)) (leaf 58384669)) (.fork (leaf 4211023) (leaf 42951385169))) (.fork (.fork (leaf 51407077454) (leaf 478410187567)) (.fork (leaf 443509318355) (leaf 42334217674757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4571575)) (leaf 45631544647683)) (.fork (leaf 4334095) (leaf 4522489))) (.fork (.fork (leaf 97318390046765) (leaf 106115691372703)) (.fork (leaf 101716973494325) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 464584073995)) (leaf 123709890928845)) (.fork (leaf 4374813) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 57056031) (leaf 4424141)) (.fork (leaf 668530540958600925356459376646) (leaf 44531361898505))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 112707257475149)) (leaf 62128917192777)) (.fork (leaf 14844279480323) (leaf 41743278143))) (.fork (.fork (leaf 94018647187587) (leaf 125907840344261)) (.fork (leaf 80814775779332) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 871577492225609516479219892256)) (leaf 87421577486363)) (.fork (leaf 58399683) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4227345)) (.fork (leaf 57088803) (leaf 4538849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 55040553)) (leaf 110512261111943)) (.fork (leaf 64328477483107) (leaf 463107498759))) (.fork (.fork (leaf 62125695672337) (leaf 136905641074869)) (.fork (leaf 69827243729007) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 119311441666201)) (leaf 4440493)) (.fork (leaf 437334549187) (leaf 4972590))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 103915459813421)) (.fork (leaf 129208120270947) (leaf 127008828350631))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4555261)) (leaf 56892171)) (.fork (leaf 4235779) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 4571561) (leaf 698225385127853240133640929290)) (.fork (leaf 1064700371365736244199323451438) (leaf 119311441764563)))) (.fork (.fork (.fork (.fork (leaf 42817151055) (leaf 4456849)) (leaf 24740957888517)) (.fork (leaf 4424129) (leaf 123709622395033))) (.fork (.fork (leaf 469013799703) (leaf 871577492225609515379708264480)) (.fork (leaf 1084509830362490931464203714614) (leaf 16084304263614980227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 96211495673871)) (leaf 4325661)) (.fork (leaf 444985893593) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 54696447) (leaf 141304224751809)) (.fork (leaf 4555201) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 99509896421429)) (leaf 4571537)) (.fork (leaf 22541129293829) (leaf 51132995575837))) (.fork (.fork (leaf 40132468775) (leaf 55777923)) (.fork (leaf 4301323) (leaf 66526963769429))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 69825364418639)) (leaf 1188499817268446144018875940960)) (.fork (leaf 4522451) (leaf 4440469))) (.fork (.fork (leaf 140204578889951) (leaf 1247920940039705221737177612408)) (.fork (leaf 80823433846787) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 53332287348761)) (leaf 136903762026697)) (.fork (leaf 1188499817268455153417153937504) (leaf 679))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 80823165411331)) (.fork (leaf 139103322218701) (leaf 4211019))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 1109271653573455062323789299776)) (leaf 51944013910)) (.fork (leaf 575) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 122606218076303) (leaf 55827081)) (.fork (leaf 141302345244833) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 437468783299)) (leaf 1143928535577245169356555534414)) (.fork (leaf 52212482138) (leaf 116008879808643))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 47245819920)) (.fork (leaf 4391279) (leaf 69827243663455))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 443777786579)) (leaf 653673446877058986333161201670)) (.fork (leaf 69823216672815) (leaf 4456911))) (.fork (.fork (leaf 4374827) (leaf 8246941245443)) (.fork (leaf 615) (leaf 1049828770395719859609753681960)))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 4489665)) (leaf 4309293)) (.fork (leaf 101716972740661) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 92918464454791) (leaf 4227433)) (.fork (leaf 4587989) (leaf 53328528744465))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 827006209981051255601953849414)) (leaf 4276521)) (.fork (leaf 647) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 119311307448517) (leaf 4506063)) (.fork (leaf 138003407855771) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 54843921)) (leaf 96218475782191)) (.fork (leaf 464449839883) (leaf 54893079))) (.fork (.fork (leaf 44964896879) (leaf 40133315338245)) (.fork (leaf 4506061) (leaf 1143928535577249675704961974350))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 62125695688749)) (leaf 96214716899343)) (.fork (leaf 911196409186092210184164016208) (leaf 4334095))) (.fork (.fork (leaf 4571523) (leaf 69825498701855)) (.fork (leaf 4227449) (leaf 466060649233)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 30239724199943)) (leaf 46440415236)) (.fork (leaf 136901614297269) (leaf 118210990497927))) (.fork (.fork (leaf 130303739125805) (leaf 114912858316945)) (.fork (leaf 4260193) (leaf 103915728511021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 58384737)) (leaf 122608365592731)) (.fork (leaf 4292907) (leaf 136905775554793))) (.fork (.fork (leaf 106115691307167) (leaf 99513654550581)) (.fork (leaf 635) (leaf 140204578824415)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4260113)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4227417) (leaf 112706183602245))) (.fork (.fork (leaf 123709622493337) (leaf 42414448713)) (.fork (leaf 1247920940039705215139034103928) (leaf 438945358537))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 53762445)) (leaf 4456953)) (.fork (leaf 66527500738601) (leaf 43354087511))) (.fork (.fork (leaf 4292987) (leaf 460288582399)) (.fork (leaf 139100905971885) (leaf 4588003)))) (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 4473257)) (leaf 110510650499207)) (.fork (leaf 4497955) (leaf 29139004497941))) (.fork (.fork (leaf 4210971) (leaf 134702322573365)) (.fork (leaf 439079592649) (leaf 2163392811492445440261135065858036871672676356))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4366867)) (leaf 136904298930377)) (.fork (leaf 42686259806) (leaf 4456897))) (.fork (.fork (leaf 141304358510783) (leaf 39033669476355)) (.fork (leaf 140204713140347) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 22541666164741)) (leaf 4596271)) (.fork (leaf 439213826761) (leaf 22541666230281))) (.fork (.fork (leaf 4538769) (leaf 4235779)) (.fork (leaf 99517413531813) (leaf 57072417))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4243781)) (leaf 461765157637)) (.fork (leaf 140204578660475) (leaf 4260119))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4309291)) (.fork (leaf 106114751783085) (leaf 4260111)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 127005338427527)) (leaf 470758843163)) (.fork (leaf 53331750035473) (leaf 460154348287))) (.fork (.fork (leaf 56548065) (leaf 757673105447744466510940487698)) (.fork (leaf 55253571) (leaf 107212249784323))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 112706183602251)) (leaf 1158785629363639204299945443412)) (.fork (leaf 57662313) (leaf 136904298930389))) (.fork (.fork (leaf 435992208065) (leaf 15976151900248694787)) (.fork (leaf 871577492225609516479488393248) (leaf 4374811)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 633)) (leaf 871577492225609516479488393296)) (.fork (leaf 4588027) (leaf 688339999733882083300511727622))) (.fork (.fork (leaf 135805190037703) (leaf 46732801155093)) (.fork (leaf 4497955) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4366867)) (leaf 53942691)) (.fork (leaf 56187573) (leaf 5014111))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 88521357615255)) (.fork (leaf 4309317) (leaf 51133264076869)))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 112705378295877)) (leaf 97318390243373)) (.fork (leaf 861672762837928402911926845516) (leaf 119310501748873))) (.fork (.fork (leaf 623) (leaf 66526963769431)) (.fork (leaf 58006419) (leaf 92919001325703))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(monoC true 19 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 85221748859011)) (leaf 46843117578)) (.fork (leaf 96214716899367) (leaf 58384765))) (.fork (.fork (leaf 4374829) (leaf 113811198828687)) (.fork (leaf 593) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 47380054034)) (leaf 911196409186092209084383756336)) (.fork (leaf 4342091) (leaf 47782756376))) (.fork (.fork (leaf 18143082831881) (leaf 61028197523471)) (.fork (leaf 53778831) (leaf 123710025179345))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 12644987756547)) (leaf 58383297)) (.fork (leaf 65424633258023) (leaf 53188935))) (.fork (.fork (leaf 139104664330421) (leaf 452771472107)) (.fork (leaf 54532587) (leaf 51132727140421)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 33538661785629)) (leaf 14844816416771)) (.fork (leaf 85214097530891) (leaf 96210421899279))) (.fork (.fork (leaf 136905775554777) (leaf 1188499817268455153417690808416)) (.fork (leaf 119307280490633) (leaf 123709085556937))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 1247920940039705221737177874552)) (leaf 67627683438675)) (.fork (leaf 127008828317795) (leaf 4456929))) (.fork (.fork (leaf 4456857) (leaf 68725718491165)) (.fork (leaf 100615985488007) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 1129071441495734758279226654792)) (leaf 118211393167559)) (.fork (leaf 4407711) (leaf 432904823479))) (.fork (.fork (leaf 57465681) (leaf 128108608643239)) (.fork (leaf 4210987) (leaf 66524279136309))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 66524279119897)) (leaf 990414901474535384244131266576)) (.fork (leaf 693292364427837485998026178580) (leaf 55810695))) (.fork (.fork (leaf 139105067229307) (leaf 1208304440598833875863278518376)) (.fork (leaf 68726792233005) (leaf 50064736314)))) (.fork (.fork (.fork (.fork (leaf 53598585) (leaf 140204577906811)) (leaf 41877512257)) (.fork (leaf 55073325) (leaf 4424137))) (.fork (.fork (leaf 141304224751841) (leaf 4260175)) (.fork (leaf 140202833862815) (leaf 461630923525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 5 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 15971647750865510403)) (leaf 906244044492244896076461097006)) (.fork (leaf 100617059377319) (leaf 451160662759))) (.fork (.fork (leaf 132505178579145) (leaf 4243739)) (.fork (leaf 4473315) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4506057)) (leaf 4260105)) (.fork (leaf 136904298930329) (leaf 99513654517813))) (.fork (.fork (leaf 112706183635021) (leaf 66524279119913)) (.fork (leaf 127008023044231) (leaf 136904835670185))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 53025075)) (leaf 114912858317001)) (.fork (leaf 117111747322053) (leaf 24740957921293))) (.fork (.fork (leaf 106115288719541) (leaf 172)) (.fork (leaf 69826572574767) (leaf 861672761804897222335639683100)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 136904835899561)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4473335) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 4489697) (leaf 4571545)) (.fork (leaf 52822711) (leaf 14844950634499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 133606435217507)) (leaf 663578176264681548157429039108)) (.fork (leaf 464852542219) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 4407727) (leaf 85221614641283)) (.fork (leaf 1059748007188411278803332268172) (leaf 2698708711537573147103288501221146424141955106)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 141303419248833)) (leaf 473980461859)) (.fork (leaf 631) (leaf 134702322327605))) (.fork (.fork (leaf 31339772813353) (leaf 4374825)) (.fork (leaf 46732801122309) (leaf 66528037642341))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 58039191)) (leaf 4596271)) (.fork (leaf 136905775308983) (leaf 476665144109))) (.fork (.fork (leaf 58384741) (leaf 26941189365777)) (.fork (leaf 35736342732817) (leaf 26)))) (.fork (.fork (.fork (.fork (leaf 455724622579) (leaf 55531042086981)) (leaf 4506085)) (.fork (leaf 56908557) (leaf 13745036271621))) (.fork (.fork (leaf 4358513) (leaf 55990941)) (.fork (leaf 62129454227497) (leaf 67627817787491))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 123708011454617)) (leaf 4407719)) (.fork (leaf 55528894341157) (leaf 470624609051))) (.fork (.fork (leaf 55450203) (leaf 96218610196615)) (.fork (leaf 105015105871919) (leaf 67627683438643)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 141304224768237)) (leaf 132506789159081)) (.fork (leaf 129207986053219) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 96210421899303) (leaf 136903761928345)) (.fork (leaf 57645927) (leaf 140204444672215))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 68726792429613)) (leaf 55958169)) (.fork (leaf 66526426865689) (leaf 851768033450251791294456725528))) (.fork (.fork (leaf 140203773452463) (leaf 139103053717709)) (.fork (leaf 103915460059181) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 4243805)) (leaf 54680061)) (.fork (leaf 112711552868493) (leaf 43433863553039))) (.fork (.fork (leaf 4292909) (leaf 62128917192721)) (.fork (leaf 123710025179297) (leaf 4292989))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 97318390292525)) (leaf 141304224555201)) (.fork (leaf 1049843277800734667185862017064) (leaf 58384657))) (.fork (.fork (leaf 54352341) (leaf 1109271653573446052925511303232)) (.fork (leaf 437603017411) (leaf 119311441666247)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 1188490447982663666200514658400)) (leaf 5218380)) (.fork (leaf 123709622509721) (leaf 131404458745903))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 53401953)) (.fork (leaf 98) (leaf 123705863954585))))) (.fork (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 69827109511223)) (leaf 250)) (.fork (leaf 641) (leaf 29140078338053))) (.fork (.fork (leaf 4391269) (leaf 96217938927759)) (.fork (leaf 96217938911367) (leaf 40266702889)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 121510062301261)) (.fork (leaf 58384761) (leaf 127008962797667))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 39192829977)) (.fork (leaf 4530727) (leaf 4538831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa7453f4ac58df629fa561c8750b1a02ea560c58b08be128410087c502392afe36e8250957b003c556c2fb088929b65368a691192009c257827104fa08440a485e314e92aa617089a1133e266c554867d112e130c4848a990b7e2ab420b4abb952e119c43d809d098622ac53d4ab9943a1ec42d28473155e287c50c8a13098e0e7c55c8a69119229b450f8a19042205242f182ab14ea0eb413e82ef095e0f4c11380fd15692ae61388027065a089c13e80fd156f2584547c335151e069255ac43d03492abe3c38a19155d2ace10d867b140228143c64ab18f0e2abe3f881a4955b1fa41b64aab9236074a554c2e10cfa130c45589c103da2a8a553c505098e0e7c4b08027065a089c13e80fd142e10f40d24aa5904214e411c4aa3909e2a8c47f89010fa2105c03183ce9547299c3c180cf0d6e018c3e88905082d2a8653488c9042205242f18a78953f2a5c54f846710f6130c04e8a82953f2a5c233809d127608d254ec591152f06c454dc71d03da213c54c8a9b1202241454b4a9b9536096432b871d056607b444b8063133a105a54dc0cf079e1e0c53388ff0fa2265c4cc8417112e158415986569533240c4838a97917a299c3e88a958d6e1e0a549c94711392a46138832d073d2a3653681a9012a1d143c886651172224c2398a8d06a214441ec85ef0cee03bc1288a19143e069413e84af044e284c07e8335151f10f435e4a8d94d223245368a8d075a09c4177821102922a1c2f180fd14f2089c257827c951b16942398a8b004e089c07e84c7150e0e7c177832d075a09f452882aa95171e1c28287f10d7a2a12544c36d082d2a1e09683d30ad210f4542c335141a0692541ca7b138222ac20b81ed00c52a064268a7c94ff157453ec66706f929ee4df82351272225a53cca45149629de1c889830ce929d64c2898714e70e44521867494e329c450d87b094e309f44c287b1148e0e42537c1a5142a1ec2536c86f14d72014534c8c905a5299e2ea84da94cb1cec23f4a63829611fa530c52508fd297e10a847e94bb19c423f4a5b871a11fa52cc02b08fd295e44f847e94ab077423f4a5388fe0d840b84a5188fe21040b84a4f88fe091c0b84a4d88fe1a8c0b84a4b88fe0f040b84a4988fe1dc40b84a4788fe12040b84a4588fe05dc0b84a4388fe0c1c0b84a4188fe0e743504a3f88fe02843504a3d88fe220c3504a3b88fe16643504a3989a2153a51bc1c50a9d28d6318854e94671a842e6847e94631a84161847e945f1a84394847e945b1a84221847e94571ecc3504a29834e1a82513c8a30d4128962db86a094471c443504a218c161a8250fc6a10ec20efa50ec6a102ca0efa50dc6a1105e0efa50cc6a1046e0efa50bc6a10d320efa50ac6a107660efa509c6a111320efa508c6a10b5a0efa507c6a1053e0efa506c6a10dfe0efa505c47f031a02fa504c47f063602fa503c47f11ca02fa502c6a10d520c02501c6a107860c02500c6a101860c024ffc6a10eea0c024fec8650a9d27ee201854e93f31f0c2a749f78992153a4fac6230a9d27ce1a3854e93e300e42a749ef865e153a4f6c54f0052090a4f5c54f0b66090a4f4c54f0e12090a4f3c54f0846090a4f2c54f0226090a4f1c54f0fb6090a4f0c54f09ce090a4efc54f03b6090a4eec54f0c82090a4edc54f06be090a4ecc54f107e090a4ebc43b017d275609580be93a7140c05f49d183e202fa4e7c371017d273603580be9397215405f49c98ace02fa4e3c0bf11221dba4e2c0bf05321dba4e1c0bf08221dba4e0c0bf0f9a1dba4dfc0bf09a61dba4dec0bf0d560c024ddc0bf078a0c024dcc0bf018a0c024dbc0bf0efa0c024dac2df0a9d26ce1808465017d26c61808153017d26be1808817017d26b6180852f017d26ae06683009353125418049a78c060c024d2c2ed0601268e3aa830093430c043e38000933f0c040de8000933b0c041a5800093370c0401d800093330c042e58000932f0c041608000932b1eac0b84993834605c24c8c33302e1263e0298170931b05c447b847e931705c4308847e93130be40b8498782e20ee423f498582e20a8c23f498382e21c0c23f498182e21c7c1df497f82e210dc1df497d82e204a41df497b82e21fbc1df497986ee090a4bbc079048525d642f824292e715d4121497184ca090a4b7c6c5048525b641683be92d715041df496984660efa4b3c3bf082a1a824b2c3bf09b21a824b1c1cb077d25861df82050d41257e46b824292bb04cc121495b83f2090a4acc85b0485255e2b7824292ab1b0412149538486013c2a749518486210c2a7494f8aa2090a4a6c2430492153a4a5c2430906153a4a4c24311ea153a4a3c243016e153a4a2c3990485250e314876e928322d43b7493f8ede01dc05f493d8ae61dba49dc76f05ae02fa49cc76f0e7a02fa49bc76f08ba02fa49ac76f08260002499c76f020a0002498c76f0f9e0002497c76f09ae0002496c243055a153a495c121048524a63f18242924f13cc121492583ca090a491c64f0485248600085590edd247e00082530edd24762838000923701b4000491990ae000248bc56b0001245600b800092271794000491185aa0002487c7390001243600087a30601242e00084b10601242600087070601241e00087d90601241600084e50601240e000835d06012406000804d060123fe000883d0601) (q (ReplayFast.packedGroup 6 0xa54148888d018206846068c29812a1d146148790986316943ad8c309873144461bc0ef07b230d62f7867698370e5c170826d18361462619c0950e8a1e4433288b911260bbc30283ad186300b41a887f706920472617c5ef06a230b628883d898570cb4535809098531fdc08e824f1849302e3c985370dae209c4808947113a1a7443885f70a8e084c24288ff167a24dc3a383931682191c37789030d4e093402a8b590d1622244af859b12222b4c605828b0f2614dc36b8901128e227434e88710a8e084c24288ff167a24dc3a383931682191c37789030d4e09341db82730aca17ac471894912be128c2cd891115a6212c440898912c225ec4c08ae515de301c5fd4c0b9036302c01f8988984f11bc2e74c25914229fc2da4c238d361c02610ca9b183f0bd460ec87b08ce0f8c3fe8c1b809230663bb810b0d5a11e41da4c178d5a0f8c23c87fd182b0ed4085804898270c840974c119492294c1c88a918f6229a454884c6981f2a745eb851f05ea2f265e4820a981b26f45028a09147e05e2605cb610d3a21c404483b704e60aec471897b12fe260457286d315de2d8c32f4c0981aa20a2603cb6b101930165fe836917ae2f4c4e1899913362a6c128869706722b042c5845f0942080408e8b09049e01ec3fa81370522223406081a102f216d2601c669016a137c4604c018d7a11ca538c1b701fa29c41cf4be980b622dc5f4864897ff28bc18e4bfd97ea12343bb4bfb96de0f425fcc4bf12be1f243218bf7837e214c4a74bf58a8a2fce44d81d10bb20e0454e4bef917a1f42537cbf114e20e7c0db8a6f04fa10f435e8bee97e3286c3d84bef92c20cd450787b097db1e443a24beb88de05ca5f4c6d505292f9e586816c97cb28640d24be3936e26ec4de8b1b0e1a194408480e897c3080c5efc77703021ab43b24bd797ae23fc3e883cf153e0f8c33488c109be02d441980c70eed2f764c5836492971e144a5825a97b72c3c50982f30c0e0a4444686f509662c1c4d689b113dd269e23e89a7047d2f664af8acb111206fa5ebca670f06033c54f83e30cd2230426f80b51066031c3bb4bd5970e225a5e9c87b08ce0f8c5e8c6690eee230406384df106602d25e7c997082d2f36261867d04692f2e1058bc99182137c05a8833178f031c3bb4b93972623ea5e2cb5f049e1f145848118978702b43154bc186062ed40b34bbf961e2cec14582f513ee2c8c00c8553047e016c30a86d50c912ef619082fc97770c2c08487d295332ca43b54a8992122a2454c4ba5969e27d407d8ba49773147c3b54bb79336267c5514bb59046061a5d9c9b505422ec45ce8830976326d451c83cb05421baa5d7c3e508de05025d6c2fb11f52eae4fa89b5140627fc4188b9d0f792ea636a887c974f2c945d2c13b0eb92e8e597836f0cb214fc21f802c97430c841c14b9f90460c2a5cec87d0daa23ca5cdc46f09152e663598a7c972f1b540d04b958b462e4e17d800e97230c441ff800a971f23ec5c6c2fb11d52aa65548a7a971700c4326833904a2266c4cf8aa302c607b455d83e30cd2230426f80b51066031c3bb4b8990f6130a5c3c8ab03d92a760b1879902aa2a725bfcb7f0f62294c1554b859426286419a81a50fe20352538c7b11436291c5268a7116ee19d44c18987170529c62fc83e704221484138832d14e12e0e1c8827d14d209c41964b8196ee19d25bfcab50f612a3e5098a19151d2ad650a8a1d04a203bc33b85ef07b214441a883ad05de2ad41e94b7d842209c4196839f068a131c44287b111ba291c5bdc3e70a420e425bcc1a9012a1d143c886651172224c2398505155e0f4c17783ad06a214441ec85ef0cee03bc1284b779192178a534ca69029129ae5358086952f027454b4a9b8f762a6a5bac5d50ff529f61038a7c96e715f41344b718d960f725b7c0dd0f292db6254819a96d70ca40104b6991aa17d25b3c2dd0e952d96231815096c720542964b61843619ea5afc39501352d7643a858c96b709fc3714b5987ea03ca5abc33b00652d5645385ba96a70abc38b4b518862048a5a7c7e509ed2d360f3865296970dac02f4b4981961dfa5a3c49103152d1618b8012968723842ff4b4185d21d4259fc8210a712cf6115868c96770e8c0534a8188d22a0259cc15715012cde40e8a80966b14cc5404b3384462a02598c68515012cbe540837b0a9d27f64fe8a80965b12945404b2b83322a02594c32515012c9e00e8a80964b23445404b238be22a02590c2db15012c7e3a48a80963b053c5404b1b84aa2a0253fca810d5e29fa58cca81031229fa58bca81062629fa58aca81002229fa589ca810bf629fa588ca8105ca29fa587ca810cda153a586ca81070e153a585c5d500b92c262aa8a80960f17542048300960b187453f4b03868229fa580c03714fd2bfe4568a7e95fb170453f4afb856a29fa57cca7f0046090a4afc95f14fd2bde43b8a7e95eb163c53f4af3850229fa578c6e514fd2bbe3db8a7e95db130453f4aeb835e29fa574ca810c0229fa573ca8105d629fa572c75314fd2b8e53f846d15012b8653f853b15012b7e53f868f15012b7654083a514fd2b6e53f80a915012b6653f888b15012b5e53f88b115012b5653f821f04852b4e53f867f048525164a28a7e95a329fc1188a80959f0ebc53f4acd816229fa565c89514fd2b262d38a7e958f) (ReplayFast.packedGroup 6 0xedc13984cd037e1a2c29b8bd90dde0a2c59e8b3b04a2305c04a87450f22199445c86f9158625844c38a8718660aac5248a4f14a60e4433a87b116ee14841f385f9073e131c545847318612b0e59d8b3d05161bbc2518197128e1b5c480889d076e09cc1288c17189e23fc49b869d10e21d1c1c98911121e257c26681bf0d1614dc5ec85470426121411d838b0a9215944a4879312062b0c4c48c4116c2165c5b780d298d3111c08e4b618dae24440cb890f12be24044a3889d076e09cc26681bf104e23fc59e89370d3a21c43a38393011217dc3c98b609883311404a87450f22199462083d30a0a30441558c69188e3114117835109aa0eb421580151815310604a87450f22199462082ef015e0d4426a85a508561814605c44100592d866058b60982f12e460b864d181e058a608ca51182209f2634c7f7023a14341a4842b005a18cc00a83ac98831fdc08e850d069210ac0168633156f18142d249ab888e0f62627ca710dae24440cb890f12be24044a3889d076e09cc26681bf0d1614dc5b288ff167a24dc34e88710e8e0e4c5ec879309461bbc145859b1676313c4d5899b142628640b18bd70c9a00c46258ab702c6266c5eb864d0062312c5578bb703da240c4d088971156130c50f8a05140224044a3889d0a8e084c24283b704e615944c4827d18222ae41a88c41035213c460d8c1d07f60bd434b8b0d13e22ca43b582fd052204bc09d81f4935729c46278901128e1b5c44e88ff167a24dc34e88710e8e0e4c4888197121e257c1db8273099a06fc345853716ca2f642a38213090a02242b282bb11c625243c984a30dde0a2c2cd8b3b15a609444d58b531816305c04a87450f22199445c8c6912c225ec4be897f13022a1c57282ef15ce270c1558893075a11cc1a886330a221fdc1ec811d0bde19dc07784f116de316c35e843d034a0fb421587a51892197c0a188810d71316e4b088ff066a2c3c54081630eee1ab423c83b50216012462d89f10ed62ef46304c5b85ea1ff460e83e315362a7c34b83cf16122f143e8842d07d6309c03d4c6993122dbc62b49ab94e209446278901128e1b5c44e88ff167a24dc34e88710e8e0e4c5ac8911032e243c4af83b704e613340df88270d1614dc5b28bd90aca25243c984a30dde0a2c2cd8b3b16de26ac04a8c690e8a25844c38791150e199417788b918b60aac62c83ad11261bdc14a83510c0a0a4444687f7005a209443e811d049e1f5c63089e513ce1bac4d98a310d2531a65b78901128e1b5c44e8547042612144888197121e257c1db8273099a06fc29b898911fe2cf449b869d10e21d1c1c9856512921e4c2518c56988325246208c5698cf2c3c540874317d1305e54e84b90c9a305c4f882f50416230426f80b51066031c3bb4c17982e058a632c6d50c6d2d865ac8b61109606744c8881a982f193460b8bbd18872a745e98a9b18861a5a631c22d111d3186097837316da034a62dca091492293c5298c5b072219d43d88a8b18bf2ddc2638c5d8a420e7c1f385f898b302543a287910cca22e444982ef0c0a0eb401683510fee316408e4c5b812a1d143c8866511721be4239875b0b4a00b41a887f7185204740d0888d052a31661278c529843187c32e4bcb873e131a4d5c8ff097219340b18a9d135627c45e54bc7978e20ca60bc12f027607d25dfcb2f0f4d26ae54e8bd717a62a6c34b89ab05220bf462149ab8d6a10b41e64c4395322f2e5e582f495332c3454c4c4f94e223fc59e893712021b5c4a3889d0d3a21c43a383931222065c487895f076e09cc26681bf0d1614dc2a38213090a15944a4879309460a2c0b18c0f0c9a313c12884b9012a1d143c886651172310c51589ab0fa20f3c54f83e313860aac4498473034a10f41e986bd05de0eb41a885110fee0f6408e85ef0cee03bc2788b6f18ae26244b08335146e2a043bb86ad08f20ed408580490ffa2efa621cc4f0dae24440cb890f12be24044a3889d076e09cc26681bf0d1614dc5ec8a710516058c607864d04a212e404a87450f22199445c8911032e243c4af8901128e1b5c44e83b704e613340df8b650dde166c59d88ff1886258454382ef13860aac44983ad08e618141a8802d0a221fdc1ec811d0bde19dc07784f10fae093c0e08295111a06843248c17034a10f435e8335161e28dc5408c20988723fc59e893712021b5c4a3889d0d3a21c43a38393076e09cc2a38213090a15943c984a3131200fc5b78c4298af00fc0694c558642098a610cbc500b61a5c00c8c20982f200c46382f50fa20f3c54f8c170eed314e3eb81c098a3042c02487fc989f0a2c47f8b3d126e240436b8947113a1a744388747072624440cb890f12be0edc13984cd037e1a2c29b8b6517b2151c10984850aca25243c984a30b36313c5388a131432069421e8b3b02c6303c326803118961af419a8961007e2622627cb6f01a5313644988b89897281450089ff0b16117c250807d0ba211cc4e182ab0536224c3ad88b9005a080408e8c25034222343eb8c3e98932d840ce4c4791d2311612e8a6d825a29c65388227004e29b45508270988725240694c41812a30a43a281a10f22223408787f7052a047412781c0987f0a540e04c3d934228645db89c3112e06940f682ab087a22ac1e98c33035213c460d83fb0d2e2b0445c88930c0a1bcc0164c3b8dee))) (q (ReplayFast.packedGroup 6 0x2c344f881a50f5a0534401803d18ee05b24f6c3fd13da03e263acb5f18e92fd62468bf497e705a45f94c45988a005254ec20b153929c65388a86988f311c1174a6d94da15a2643ca7108792ad65388ab496ff29c45bf4bd3835213c460d890315360fec5e9864d097209444d08bd5176d29ce22b8a72980b30143d04b8592c22e12547ca7112c22a3a642c88511ba09f2554ca13143a287c19a87b104fa035446e865d110a187a5e4c1a909e20f1c17b869b0e020d5c2268bc9183a09b432684c3097209445db8b871551320e00183ff0c2532061288af189721932621ca3b147e0aa24edc2fb096927663958c4187fe000a60bcb690be531a633b85ef07b20d246344c798f5a00f2537c27d17ef1ec41968bca98630d3c0694c4994922944529839104fa1ec4290861f15870f9c62dc8dd110930e61a88c3898f731ec62d8b6315a6243c48884a3032e2b0c624895f0dde0a2c59e891302c62ff41b48c3112f62fdc54288b918fa2d7c3458a6e98632b4c4878911186209cc37e8b6312be244c63c8ad3121e244461882730dfa305c4bb8962982f2b4c4878911186209cc0048c4913122cec0d6851507922fe4438816313860aac5fe836918fa22e444984730f0e197431c86fd16c6257c4a784eb0842084c22b840b04222f641388b7d04a2305c25c8c4113b2276c519864d142e1ec46078bd312c609f4553861f18862a6c1e9888511f61a5c177860511ba0e9c1d6802d0b0623ac31987bf057e0a3c5d3842b01222bf42ca8af09883058c4e182ab17fa0da463e88b9112611cc60b8a330f6231045584c7f989a31f2537c8f9037e0914270810097ef257c5fb4af195e217725beca1f155e2df413e4c7d835213c460d890318fa12e419c864d158229ba63ec251133626845db8bd7112e07b432688ab00620fec560869694df2f4c54d869698f702543a287910cca22e462d8ad3121e24442518197158631244af8c7b150a2fde271842117ed31ee569890f122230c413986fd16c6257c4898c7915a6243c4888c3104e61bf4624895f18f602543a287910cca22e448784eb0842084c22b840b04222f64138896314de02543a287910cca22e437c8a4914a2294c1c8827d0f6214841f388dd110a187c32e878708e61d6c2d2802d06a21fdc1a4811c94df0aac619889307a611cc2828aa716fa29ba63dc94f12ee258a63ccb5f0d1606fc080838b048a23e45828962980b19d439b866e98b72b4c48789110946065c561895f1226316c5af868b037e1334080840b04e60e2c10986fd048a13ac4a7897712c631d64bd897f000931de0568c7182120c0a62dcac3032e128c377828b0b362cf462d8c71130225ec4b08ad3121e2444624895f167606b428a83c918ee06b428a83c9130225fc4bd896712be24444878b3b15a6077c27584210716084c4f38a850632102c45c8ae5037e2f645738b6518ea23fc60b84b913b219340b18bd7181e2f4c6218a9b05fa1a5c148842d0d6a301436d83cc98eb09444cd816317ae312c018864c98ef253c42981bf0202138c1c58c61150a0c641f388b915ca17e4573839f18ee305c25c89d90c9a058c5fe8bd7181e2f4c1b48c4315360ce400186970b1608b422f842d0e56128403d820118e931de128899b1426286450e8163066a06943d88bd71386131c32682ab0fe231dc0184c7198e225dc569890f1222128c0cb8ac3186209cc37e896298ef03542c5882908be0a6c25085d100f931d6584811c987f162c22f84a100fa174414d84730eb6224c01688b90cca080406d811d03c630fc6124c6d875a0d42639cb5d18192f265e48a9c98e324440cb890f12be2b4c2518ac3129e13ac109840b037e2d945ec842108ae316c62486ef0516166c59e8b3b18e21b7c6398c6d153931ce128899b143e058c13e8bd716fa19345578c4b006131c64878ad312be128c561894f06c609cc2308937167a240447f839318df0f2428a81ac98db305c25c89d90c9a058c3bb8c0f17ae2f4c0638c43153620cc0018697016a08b426f872b085a230410582f5165213144304c5b95a6243c48884a3032e2b0c624895f012a1d143c886651172316c54284e3084206fc429894e98b72b4c48789110946065c5618c4918b531ae17d85a298bf261c5248a4f14a60e4433a8c5f0f612a1637c882912c22a144c389e708e6224c1558a49149e294c1c886750f621cdc30f866f110a1e843a64a85832619740f980d51509279e63083e70bf20e7c22b896115162df462cc4c714dd318622b83890a421cdc53a4c3f834222344618c3e9893257c4bc853718af253c0df84eb0cb6102a62dcc5b079214540d64c5b958624dc0cb879309462cf4488890f15a6240447f86b314fa2fe44388747072630c4139800913122b4c487891112be316c569890f12221acc53e8bf910e221444298b6f18ad316e0df84cd081609cc10986fd09d6253c4bb896294e70e24290873714e5302e116858497d32c3c5f44c67908a319a5b0cc0f188531065be84c704fa0e7c5228b7b0bf130c64af84cd06c62fda62ecb7d04fa291462e8bf0987b00fc5fd4c4f96fa09f45378a4518bb131c62e8390958729c456181631222065c487895f1202251c36b889d076e09cc26681bf0d16266c5eb864d0062313c377890317b230f2561ca71189e24440cb890f12be24044a386d7113a) (q (ReplayFast.packedGroup 6 0xd42545c1e31596249c4af84e3037e27ac14680950e8a1e4433288b9112611cc5b28be30c662a2c5b78c7f0aa60cd453686bd0c0a321c0168c9f16d6252a64fcc5d16ee23f43b6894b12c6069437e85a908e21eb4139838b007a17ac0bd86f7180e262414883830f360cf464f8595085531fe155889318fe0aac449847317d22dac4a54be9916e1bdc14a8291111a0e0c43e89ed14621ec4263839f17d20cd435e8c87034a11c43d680f50f3531fe0168a710c092a2e5458472999725bc04a845718ba1d143c886651172270c1558893151611ca647c92715a6257c2518c7b097e29f435986d7129e190c438885108b61e4c6474cdd93860aac66e8983130a332c4c289271596257c4ba898f037e133413986fd12c5332e4a784eb0842084c5f8840b037e2d94052822902c62ff45e48bd306d20bd434b8b8b13e22ca466584b904a227fc5008a05155e30fc2398c7e999719345b088fb13fa0e9c475813b199533764e182ab124e2b2c4af8cdd19ae058c5fe83691716162c22f84a100fa174414d882919b212e41288a1d151e2e143d88473098e224c1cf88b90bf219941f38cd518c22d9466d4cd792de058c66b89c30556058c4b789271596257c27181bf16ca332425c825114260cd466a86651172224c2398a190d7a321c0d24cc982c62ff41b48b8b0b16117c5e482f517a61a5c59489f111fe19346078bd716c20bf447d8291074e1ad409788eb19922aa45e482f513e219346078b6105fa0a445eb86b519992aa60f180db0cca22e4554827919a52aa64b789c30556224c23989f10276333c3d88ab1098e0e7c196827d14220cd435e8c870349335e22b8cd708ae270c1558bfd06d22e2c2c5845f094201f42e8829b10522f2417a8bd30d2e2ca44f88b0d16de249c565895f1402280c5548b7d07ce11cc3ad852111260e4445c866501b633540f18b65037e0f2c3e4844f005a21c41ed88511296007c5b58b67047e2ef43674cd784a212e43268cd699bb249c4af8ad3129e190c438885116de034a66dc4e3037d33660b18bc905ea27c43268b6111f60e9c4758bd30d2e2ca42628b4f13fa04ec3ae4cd782c62f2417a89f116c20bf414886b517ae303c62e8bfd06d22e2c2c5845f13860aac5458473112622e433280db199a078a66acbfd06d22e2c2c5845f01b6331c0f14cd3885a0f32668c9fd1995333e5178a330a1133365e9869711fe03ac21683cc999309c45348391165e2d3c09d8cc899972d3c664c4c50eb9331e5e482f517a61a5c59484bf14fa27c458686b3089e331c4ff8a01140627b42c9887d052222341c1861507ca1e243b54cc797920bd44f88bd30d2e23fc12884b90c9a303c5eb8b6101d60bf414886b5085a0f32646c9ff140218aa5f8ca79073e0d14263888517e21ec4646827c998b2d7c1824a75842229a45bb8a74937b1e9c07383e905222234478847b017a17b42948a20992f2dbc04a87450a221b1c0f1844f0f221fdc08e8c9b049e2ce41d38c971379330e2a98c6699832dbc0a1894a997f258453882ef0b4a0eb423982ab18be2a2a65ec961012a1d143c8866511722a2c239889313860aaa65dcb5f11f132e64b189890b5213840bd4cb788de05f264ac5ef0cee03bc12889ff1402280c4f68c9507c932d62bd86c70bde144433b835101de2ae41284cb3953e0f3c3e889d3118e0f32658caaf08e532be04a87450f22199445c89c30556224c239896f151530e661c8250986f30dc1284cad812a1d14363851106a20eb43eb8c45005932ae28886c703c52fde535858314d22a841c8827d148e2fda5e5cbcb0f6132a6457881f0895329e2258ca5977614fa651c7770d5a11e2650c091072229a42c14c59868a22142fc88dd073e316264fcb670f721b6433a4c9d808e0cac45f4be994222fa413e8b37065a0e445348270992f325c5f44c67966617b45f449eb855602543a289eb089e078c363851106a20eb4177896f14e127ae4b780950e8a1e4433288b90556224c2398acb124e257c27181bf16ca1db44a989eb188e071c3638511088e0d4408e83ad049e0bbc53683351502319c5f48b6b129527ae0f189eb17c60d443fb811d049e326c1d3809f13da280c5b78c9d049e2a046338be916d6252a64ec3350d7a321c64e827114d22a844de8390993b327450b81a4993b09f4196839f098e1ec450a81a4993702543a287910fee047412785a30d4a12d40e08c29096e31ca4deca47049e027c106894b16d622dc37b82950522223437a80c111e206844de8a209933027c63581c097c70eb41778a6d14de0cd4138855314d20e4459b8be916d61d0c4a549eb8cca22e444984730f0e14145bc8aaf0fe20f4c35e84f105de0cd41d68b0f0aa60d443fb811d150e2a0417a8c1d15361a5c5e28331034212d4148888d074e1bd414a809f038227b430d80eb136627ac5838b2517c526f623889ed184a26cc4de8b5d181a2c1c1c782830f35325e5b5894a992b2e842c94c93812a1d143c887f71852047425a824f074e027c4f64bbd977a0e0a648c2790079323e5b780d29587293c5288a530cea09f43d887370c3e0e245614c8d91ba2934645c3e70cea1cdc1c44a7988ae084413885f9065a0f9c13e83890a421cdc53c4a6f87a629b42828335141e28445374c8998ba14141e982ef0b4a0eb423982ab0f0e312432e4a87889e) (ReplayFast.packedGroup 6 0x2abc5b04ba793fa2e9a5b0c58b08be128403e85d105361d6c01686f30fae0702607c64d02c62f245e98c0f05ea1a5c4f88a99164627f447d83a711d604ec3ae4c5792ba058c47f828b17920bd462b851f0fa20f3c54f83e30cd2230426f80b5181e193425c8251041e2d1c5b089f118f62fe418f89c305562ff41b48b8b0b16117c250807d0ba20a6c4148b8507ce28743d88c7b140227fc1458bc905ea1bbc5e98697165206a4278859b16762cfc4938acb12be1ddc356876503022ebc50189ff16522cfc4af863f09c61fe40df8cd116b6038c5b28607111a21f44f64baf98c229e41cf8baf098e2abc3ad8c4b037e1f2443888bb0ff233445ad886d11d600b41d386f30b460702625cbfd06d22e2c4e182ab08e6224c45c8b65014a08a463e8c4a975f162c22f84a100fa174414d8829170a115c1f38521140628044ff859b16762ebc539875b07222cbc6638b5b01c621b401683cb0de632644f64cc798f62fe4135810316522c341458b3b167e249c3fc8cc70ba618d44758273100e0e9c24e81ef11f6065411f894916d62fea665c3e70712148439b8a76970b28743d88a1f1432064c2fc839f098e2e1262bc28b02c62f2417a86ef17a61a5c59489f116762c343b588fb074e23ac59489f102763342663cb59167e249c48087f90ba622ec13988710f960b8c3e48b3d005a2f64358868319bb2d5c0e14c3f8f7e1bcc4304b6182c60a2c5e482f513e231ec5b08c3f130626145f88bf919ba126c18f8789181e200c32684b9156209444ff8a01140628146634cdd85161bbc59d816317920bd45e98697165227c4586876b11f60e9c475813b19a130fe5b0816305162f2417a89f118f62fe461f849b063e1e24607864d097209444ff8a01140628145d78cc6987f04ec145816317920bd43778bd30d2e2ca44f88b3b161a1dac47d83a711d633425d7c45713ce2df2663cbfd06d22e2c2c5845f05162f2417a86ef17a61a5c59489c3055631ec2cd8b3b167e249c565895f08e6224c45c866501b6078c66381bf0f9221c445d87f919a22d6c5d7817c998f2ff41b48b8b0b16117c4e182ab08e6224c45c866501b6078c5b28c3f198d2fe659f89271596257c56989010d6629f425f8bf915260edc13985d3099a33725fcc4bf167e257c5fc887111761fe40c7849918ad2e165c2827d11ba06944428bc38c3e07ca61fc889187d2d8663d89271596323c53e86b318f62cfc493863f0ff2138c145816317920bd43778bd30d2e2ca44f88b0d0b362cec5b0864d0972094409d8bc309361dac47d83a711d633425e1c9c302762ae41a88a03140227fc565892712be06fc5ad8bc905ea2f4c34b8b2913e22ff41b48b8b17861e246658cd097872f2417a8bd30d2e2ca44f88b0d0ed623ec1d388eb19a1301e33280da99972d942c5845f05e6181c4758291111a0e9c1c1887d0b460f940f180db0fee07043e2811d0d1627b261fc68b18fa30fa5b0cb3b05161bbc0b18bc905ea27c45b088fb074e23ac5e986971652332a65ec2730012262253ac78708e5332e09d8cd0991f12fc59f895f0c7e138c66ec7f9031e06fa5ccc4bf17312cf65a7881f0eb931ee63d84bf14fa1acc36b845b0dbe065c3c984a3167a1bbc145859b1676249c565895f15a6337463d84bf14fa1acc405845b0dbe065c3c98b3d0dde0a2c2cd89131676249c565895f191e332c4c28975131e06fc26682730dfa258a665c9531996058c53a80950e8a32fc1a885110d8e078c1ec85ef089e19dc3c887f70cca18cc565897b15a6257c4c088b9150a0a945728ae7124e138c0df876d107615341208961130e25fc4be8967197a317c155889308e62a3c62c825107ce03bc27887770d5a11e41da810b009214641368583180e2d8c66282e118362dbc48088ff023a046c3e2894b0d2e2dac54d83fb183a19f417a8a83161a27c411f83cf06061f4441180eb1785301e04a87450f22199445c82ab112611cc28886c703c6113c3fb8b65180e0a3408e8c9b192e093c1d383910e4a027c10685210c362ddc4ee89e50cea1d645158511012a1d1436381e3089e326c1d3820d0f221fdc08e824f16d22dbc66088d312962d9c5b5879b116e12dc61d4a2b8122319c19a86bd008621e464385090f3628ac0d24c07812a1d143c8866511720aac4498a710c0a2b9c5b2802d180e2ddc2908391148e2cbc64b8b5f060a33040488b3103ee26f2603c0950e8a144436381e3089e2d9433a8a4d0eb21ee46038b5f060a33040488261008e0d54148838311e21e6c3d68cc31441301e04a87450a221b1c0f186750f721d645b7844f16ca24dc1738c9b0bfa237c1d3827310e2083438a88cd12961e6c27a8c0716a612dc0a186d30855332e0b18ccb124e2b2c4af84e310761db417f81bf13d602543a287910cca22e46578c110556224c2398c5917ee25bc5458a8d16fd2a2e33288b911262d8c53882ef0c0a0eb41a886330fee2a2c2788b6f16c61bcc220840706921a5c2158091023a2a6c57f887b183a119c17a83e3161a27c459186691182137c05a89630b520e2c0bd89890b2a252c2ee89fd169e2dac577823f17c223ec1d388eb08ea04f43ae4a8b805a0a3408e850d0856234c0648cb893d7270c1558acb124e257c27181bf13d60a345458cad089e078a545c96f12a61db41558a8b012a1d14363851117c6)))) (q (q (ReplayFast.packedGroup 6 0x29f44f986b312ae0aac62381c718ae02543a287910cca22e444981630dde166c59d892712be2b4c47f8c9d0eee32a43bb8c57012a1d143c8866511720aac4498163167624dc47f86f3005a311430283ad07a60d44643851107b21b1c2f7867717ca094407784f10d5a11e41da810b00921ff41f18a9f079e1f44262813b177610b41bf82f305221ad415b8723010a078c0758cb3034932a65ec83e30ffa012408583b508f21ab42788b7f098e0e7c62d802d103e329c6548a8f131e253c13a86b916d62824114811d1926111c61b4c9d96ca2d6c04a87450f22199445c82ab112614141e982ef0c0a0eb401683510de614443638085193a078a60ccbf10a0a2de41e984f10c0a00b43798bd907c61ff460c80489413093c55d88b718c61caa649ca03140a2ae41a88c92951f2dfc1c88a6904e20cb4547825101de19dc2f783d90a220d441d68cbf05de29cc1e94a8f943e2a3c13e4c5b988a18141d68be518712f6654f83cf0fa213145dd842d0616218441182c497cb0f4c6438be4977727cc09d8cd0993b27cc09d80f519a22eec64e4ca5942e2ac2654c81f169e27f44578ca519512a161558a5118ae02543a287910cca22e463d86ef1676249c565895f150a31ec59f89270c7e138c5ec84bf14fa1acc4ab85df0ff12a1622b8a8517e2316c28283e707a6148417783ad06a21fdc5048b65014a0a341c8811d16722f140d0888d026e131455d4a09837e1f2443888bb141225746074a09967e12fc53e86b312ae177c3fc49c783fe271655688ea989729443c3865d18ae02543a287910cca22e463d828b0b362cec4938acb12be312c4e289c7140e28245298ac30c7e138c62781bf192202544fb8c489897294462b80950e8a1e4433288b905162cec6258bf114a22b2c4938b3b0516315c62f8c4b18b202544af84e305fe06fc64c87450f22199445c82ab112627dc5b186f30b3e1f14459802d188a18141d683d306a218cc64387f7085604741148a71198e0f4c5368c5d17ee2ddc0488aff192e26342ca894918f9325e33a8a43149a0e443d88a6904e229ca64ccacb124e257c27181bf16ca18fc1558c57012a1d143c886651172224c63d86ef0516166c59d8c9912ba323a64cca7d19321b1c288835115722eba64cc9f7167e1acc4ab87f9193200b430283d3190e325c05688230606331a648c50507a62abc4fb8b0d167e2d8411f82fd0c2a0c0c148888d10461bd40d080ad160e32445ad87f912ae1acc53e84bf0d161f5c614802d156e0d42648cc91156131265b187450f22199445c87870cba2b0c17f863f14a6141435e83d3149e29245058a07161a2cfc5b0859f0f8a22cc379823f005a1854302888d0b4a21f41a886330fee10ac08e82290d160e4425f8a6914fa1acc4ab87f916b627b42a9833512c22c1462d8c490b062ddc04886750b2a2522561c457150a2b0c4c18c48989f31ec59f89270c7e138c5ec84bf14fa1acc4ab85df0ff12fc622b8a8517e2260c6274c9796b6069463c808503c5326e00c8553116d31e60a68c7899332d6c4fb89fd103e326454c831f167a23ac18583a7104611143e9886113a6327264cc81f13fa23ec00183a7045a23ac3958b3d13a22182663ca9910060692538c96114e129ce5538a6e98fb1854446864905fa0a442748b0d066a283c5088019146e154c52a8b3700b525263d7804a98972abc5d74ca7969e27f421f83cb194d2d860a68ab098bf315c04a87450f22199445c8c5f08ae2a145be8a51155e0a2c59d8bae96fb2fc44c18c5c975f27dc4df89c10276334417988eb05220e9c37a88fb160e147c54c4c3d967e257c05281bf0f9221c445d85df0ff1317e63d8b3f124e18fc2718bd9097e29f435989570bbe1fe2528cc57012a1d143c88665117211cc44989c3055532460a68c9094a7294c3d88a51098e317c1cf4a85930a2a12628c3b518a20bd2549c321012d317e5278c5e98a70dd429f4abb96121f142bc4c5f98be260c4c2867504fa2ddc608c32d042209c262fcc5f18212e9e5308a5498b71e1c3f8865d034a285450b87b104fa316c30f4c3192e630c24f3cc590f62131c1cf8bd30482279c53c4bd398ea23e45fb8aff01212f2658188f8981f2cfc493880117b21fe43e484ed1175315e1458b3b0dde315c5a2836f181e12e4128816317920bd44f88b23161a2f4c34b8ba711d60e9c47d823f0b462edc0f68abb07c619a446084df016a287c50e8a03140227fc018807f0cb2250443189c3055606a42788c7b0b36249c4af8ad30f622e146298a8f155e09f4263839f065a09c41088a6916ee29e43598a7d097e2dac3b68a9312f22dbc24b4a938eda0ef421086b314fa12fc5b58913124e257c56989010722290c33a8973129e10e45498835100e0a5c61e862e98a7162c22f84a100fa174414d875b005a1bcc6294b858b16117c250807d0ba20a6c4148a1d0f622e141f388eb074e168c50089ff175e27c45918b0d11d60e9c47d823f16d6168c50c8a13140227fc210876d16fa2d846258975066a1af464381a49897253c13a8bfa96fb1db43828421143a1ec459189f1161a287c50089ff11d60e9c47d85a3047e1dac5b58b47041e2d845478aaf16fa09f4263877716ee0e7c356832d0eca09c40c08a690722290c33a826b189625241a781949897253c13a8bfa975f318453c839f098e) (q (ReplayFast.packedGroup 6 0x166c14586ef18f62fe4431807f174e1ddc5f8876d0842316432c836f168a312c4fe87d707ce249c4af8ad312021bcc653839114d214842c18b7717fa29f425f8b8b18f214fc53085c5115e19d40488c3112c5312e625869697ef00b430283d314da29c45fb8a9113e2321c5868c7d034a28540a687b1047e2a9c47d8271074e29a4475839113fa14fc285813101221ebc4b7849697a70bd460e87fd15360f8c34b8bd317b131f65868c7d066a006411f4bd38cca22e4449847318b22d8c3e2859f17a631b25c5cb0d11d60e9c47d823f16d6127c4b9849692c7261c4b9894f092e251c44e87af02d6258c22c83b097fb1bcc4fe8b0d0556058c5fe83691716249c4af8ad311fe1acc5ec83e30cd2230426f80b519260e9c055844511f6218411f876b13722dac24f831f0a3e148c59e8607170a223458384b3135a27bc4a9894f04ea0f42649c8eb027631e25d3c4f1012a1d143c8866511720aac44984730cb214141e98605174e2ac46528b6117452e9e17a82ab112614141e98605174e00b261ec9fd06ea1cb40b04c5393fa307454d86970eee1ab423c83b5021601243fe83e3153e0f3c3e8842d10c21fd42228291074e13a44758c5314a92e9e60e8a9b0d2e1bcc5ec83e30ffa012408583b508f21ab43bb4ba3961a1964016836f168a27f44fb823f05fa23ec14883a709d223ac5d18c79174e14fa5fcc95d13862fe462b80950e8a1e4433288b90556224c2398c3d17e21ddc1558c47038e04e4133801b0a56166c62b8c7b167e249c31f87f916b62b2c4af84e3037e2d9405285370452324c12886dd023e155c17b869b0e020d5c04a87450f22199445c88930dde294434b8a9b02c60a2c59d8a7b0b36315c1558b5b1926094462381c7027202543a287910cca22e444986ef14a21a5c1458b3b183632d462d80ef005a311c0e3867718d217bc1ec851106a20eb417783d3190e2a1c04281e29837058c2788b4f13fa27c4586866511720aac4498a9b120223fc60d86ad18960fec23c802d076a3114302810b075a2f9402483510a321fdc136811d05c2093c33e8a83138204ec1e787d10a3e0dfc3b582fd0c2a23ec148888d074e1ad4097882510fa23ac66789ed0eba2d5c4e4869301d60f3253dc2f5183a1134278826d156a316c07782e1005a19dc63489fd169e27cc1cb867d14f617bc1fd89c10dda04ec45583d90eba07b422382f30c0e23ac551811d052222341d3824f104a21f42d189ed03822d5c0758692987b315c04a87450f22199445c88930a0a0f4c302828b0dde294434b816316f213c461e802d1676323a649cbe51866324a647ca9b183a0bd46258776987b2fe463d8927159630f25fcc9c317f12a1609f886a97f30aac62381c70272099c00d852b18ae02543a287910cca22e4449847318f62fe43778a510d2e2a6c0b1828b16762cfc4938acb12be240447f89fd169e2a145f887770c7e138c64787f9037e2d6c5b289f3193a249c63d8c57012a1d143c8866511720aac4498473150a2fc459f863f0bbe1fe264ecc9d16ca06b458689f316b6315c04a87450f22199445c82ab112611cc3bb8c47038e04e40b1828b0b362cec64a8b0d13e6315c04a87450f22199445c82ab11261ddc5a789fd1536058c1458b3b120223fc6228c5b075a13c41a88c1b0d5a14441fd84790d8e02141da81e30216012428c826d05c219f4541813b0a2e0f3c3e8851f01d61dac17e88fb05220e9c35a88eb079a27243ae4c95805a312c2788b7f156a32d4263839f151e291404281e3192a28e421f8a4513e62d3c4fe82fd0c2a23ec64d8291111a0e9c1c188f107d223ac3d384750a7e2cdc35f83d507be03843cd8a030f5a288264ac76b047e0c7c24d8789003231e464a82f307b20a4428888f106a22ae44018a20993b0bd460e84f116fe2ad462d84c7005a0e7c54781ad148a10fc51c8c9d04a21b7408f855705ee1a6c3808357089a09b417083970cfa0fec376813b15061d741e782f30c0e0c2c3e88291111a208c1bf86b511e20fa43e987a705962cdc4e98a21118e09e41e64c9d93e62d3c4fe89ff140627b443e888d0c0e04ec23a4c4b961a27cc5a789fd1536240447f8c1b0d5a0fec23c83b50216012428c826d05c219f454186ed02760f3c3ae87d111d6147c5d6876a950b0a2c3778a510d2e2a6c0b182ab16f213c460e82f516762c344fb8c57012a1d143c886651172224c2398b61047e23ec1d388eb05fa0a4435a86f50f0e1fc45578b4f13fa23fc0d28803137e270409d8b070eba09e41bf89c907992ac650a8ab098f32d3c4fe875d065611d2617c2fb0ed12afe1558c47038e04e4133801b0a561ed455f8677157230ba64dc2fd0c2a0c0c148888d104623c443e80ad193631e451089ff140627b2548ca43149629341c88a9104f9306619082b694a3270c62b80950e8a1e4433288b914a230645428bf11596249c63d81ad12ba323a542ca8518ae02543a287910cca22e415588930516312c17a81630dde2cec47f850516f20f4c2788605005a1bcc5ec83e30ffa012408583b508f21ab43bb4c6d8f8a1bcc08e802d0fee31146364c19950a315c04a87450f22199445c82ab11260a2c62582f514a2058c3778b3b11fe3064528828b18960bd454284bf14fa1acc4ab8c7b167e249c565895f0c7e138c210876d0ff206fc5b28b5b097e) (ReplayFast.packedGroup 6 0x2e2c1a94b3d93fa2c944f14c1f928a2bcc60f4bb388022cfc50189ff0afe2eca605c11d0fee1e42597c98b140627fc5d88b2f18160e6a649c3ff0a352e765ce89ec951f2c245474aa796961b8263ecb4b07e52ee65868b4903d62ee25c6cb8d0ed1258e4758ab585f619e25f7cb0706421bd2482cb5901c12f3e2b08259079e2f3c482890117dd2f3e5e78ab4950b1a6c3808357150929a609c8a71838e311e62380af05de29c41388a690555243617783ac95e31744533c07d155f12845fac45f0b162fc65f8836917e92afe08f8abf14a62aba5f8c0310c9a0ce45f84bd797ae193425c89a104a12a7e0b18999153d2f5e0b1899917ad2fc65f8825098c317e463083e6933f267c5788a66933f267c1284b8782c6265c54fcab507c62a7a533c163132e2f5a54aca9514cd32fe4c28cbe983b30c460e84c2986330c45c3890d12022982618c9091716225a530c8bd15452e2e5c58a61017e1fcc1804a6194c21dbc3a080be94c30004407830097172e2c53080010a4e0c02530c76f05b202fa5c5c0bf026a0c024f3cb7304792a265db81ed1342267c2df88ab0fd22a2444b4be593362ad454f83e302c529f657f825f08a1278e5a7853e97b3280c5008a7396b212aa547cb5f140a27fc07f8b350e1929c61e98a71151e29cc3d84b6196922c3459f8b610ec52e8e2ab82f6952f2a5c11a49b1935e26c42844c0d968607fa5f9c0c717e52d765ae87731819312e3318b1710c1314e45584fc994b21c4321894e98d3138420d4c678cca1e42535c94503a529be3d78c2b985609f25f6c0950cca2fb260ec93b183a037c33488c109be02d441980c70eed2abe28283d305de02bc0e3813904ce006c29587b50dba19dc12885ef155e0f6423985110b4a0d4255ac0cf079e1e0c3e888ff14cd29e64b08c5d15222e02630cc6114f1305660a8518983b0b8433e8234954325c40694c3393fa2d3c3ae4bfd835213c25f8c99b17ae058a53bc9fd169e03ec4154b7780962b7c3994a69949e29241088a6916ee29da5facbf50eed31661ff831096c32e4c3b54b7987762c6441b4c1f9556221c0e64b9597ee2e545524bb586162ed45524c5b9686246413b4ba796be28144ff8c25117e319663281a097f3270c5fc86591676244c2cd828b0dde315c0b18b4506de25045d38c5b005a025460f8b79183e2fe432c8b3b1226166c14586ef18ae058c5a2836f10c6250403f8ba718b600b404a87450f22199445c82ab112611cc5b08c5917e21db430b89f1161a0aac4c587450f22257c5fe8a8f05de0eb41a887f70fae30cc11f8303104602b445b8971049e0474581836497fb257c5fe83a715412d863a287910cca22e4155889316c211ca5bcc2f513e61d143c8866511720aac449847311fe2de45f886170eee316462381c71316257c60e87d7156a0e9c2d18bf704a203bc33b85ef07b214442238351075a0bbc4b88a6f06c92ad647f8777183a0aac55a895f154129be536898516062c0457d811d14de0cd41278a6b146e319c0484c1d9306257c2788c1d0d5a2a6c23c89fd0d2e0ed408580490ffa0f8c54f83cf0fa210b44308445074e23ac5bf853f0cea31a45bb8ab18422160a5bcc7450f22199445c82ab112611cc4f982ab16f213c45588ca51316314a619cb6b093e25c424b4c69931617140488afb12e20d925fecb0d11f608fc5b5849f12e2125a550c9fd131623ac08a853f16fe171452a8aa112e2160c5fe4c1f97f2196459d891305161bbc62b8163168a0dbc4a08ba718b600b41558acb0de60d2434b8a9b183e2d8c04a87450f22199445c889308e6311c0e38b7917e209045e48c68983f13c460f81630dde2fe432c8b3b12260a2c62b8b4506de25045d38c5b005a0d245b180950e8a1e4433288b90556224c2398acb16c22fc41208bc918660f4c5478c8718952d866528ab116c22e8a62dc0950e8a1e4433288b90556224c2398acb12be23fc3028c5b07a613c42828c8717e21ddc12086170d5a11e41da810b00922a3c3d884c7073e312c5ec89e313ee0bd460e87fd15360f8c34b8a9f079e1f44216897110c21fd42228291074e13a44758a7d1316261452a827d0e5a0cb40b08a6b0ada2ff25ecc4f10eee1ab423c83b5021601244c588ff17b20f4c6438b0d17ca2a3c1e98c8711d604545bf89e697b30bd460e87fd15360f8c5ec869694fb285c0d24bfd97ba2bec0484c6d829a1cd441c4c4b89e2262c6258b6318da1f145e44c4b8d2e2a6c60e82f513ee2c345f2811511d62dfc4f34be5874e23ec11f814d03492a3e1e98c87142a06925bfc9fd0a7e041c3ae49e794aa285c0d24ba793862b2c4898c5717f2250432c82ab174e279c04a87450f22199445c889308e62de45bf84c7073e2a3c62d802d168a27cc5f24bf793fe28040e04be58fae329a4f3c0950e8a1e4433288b91126316c0168b79156a11cc62381c716c6101c1a489e718d330cc6348be501de0942597cb2f079628e43d34bd3852223c45104ba789e2315c04a87450f22199445c82ab112611cc47f8b3b12260a2c377816317f22e9c3bb86ad08f20ed4085804917e2090432c894115962f4c62b80950e8a1e4433288b90556224c23988ff16760a2c377816317f2218c03f8ba717e21db462c865906de2d145fb89f102c613c462b80950e8a1e4433288b90556224c23988ff1676))) (q (ReplayFast.packedGroup 6 0x2b0a6dec90b05f936ee5cc8d8f00d232926dccd65179936de59589a6977327d45958bb89b6b240c4838db3917a35a2578c9c315e136c63d78d849b5f2c146c24dad8106334a665c457199536ae4b08da99ab230226d3cc871aad36965e38c029b43305461a8da09b4726dc4dc8c0c933b2ac46508a431701314e629899d0b5616fc093499d933226745514da189e2328a6cfcb231ad9367659189f1041e080c6cdcd6d171e30ca6cccd6517992dd60e68b749b2f27dc4fd8c51170e2a7c5e78a60994f011420b87d1112e16ac10e86e90c32329a5bac8bd008a2dd25d7cb4916462eba4e3c045082e1f4444b833f138d365602284170fa216ac01a8ca699372b5427088ed1935364e56b84e10c4a171a5dfc98b021221cc5df4d91928e02cc0b5889c9b1f251c2c383b71139363656a84ed0c12326a6c5c98b0daa0fa45df4d8994821b5434480a29b0f2b540bf8c9a9b0b2b540b78c9a9b07251c11d889c987b262c0458bbe9897262c2c28bbe968706d45a18655085a312a53ecaf714f92f064fc8b49165626d45868b3f0b7a10743c78bc1047d31b65868b49086631b25a7cb4f0dda30f26c0ca3d16e2051a5a9cb53140219ca6bfcb6d081d2aae4a28b49155535f65a887789af72d943a74d7996ca281c27c4d7793722d041f84d75968e18f26b9cb4f13fa11d26b8cb4f13fa20aa6b7cb4f13fa05825ffcb6d17fd35b65868b490ed52f9e5a48be6934f2d2458689a69ad72d24586823e94172d24586847c96af280c5ab8a0b0d2535a602284170fa216fc4e34b0b95a21b543258b0a952b22f43e8884f15292a1e4b283ff09de2a1a6b3c9650daa19245434abf8eee060455f85570c1d2fce3bb8bf303012e8e3bb8abf1745308e17a8c2306ae113254ec2f5153a02d426f4a85950a058a6b2c16304da0b826b1c16307c6119a6b0c2350d2e14c41fd4a9b846a1a5c33e8a9a9abf08d429880f69823304413e4a6d866a00b435e875a921b0cd41558a6d1219357619a802d14da1812600cc0106693026604833494cf0aac2158a6711260102622c2ab005a31141d64a7185560f4c4864c4d989a0aaa578caf105360aaa5fac11d03c62fd43fb80da955f2abc100811c9357047453889aa94d329a42bd81e2980f078c6038bf4986b094461a80ee980b30141c84ab195620242623cc4709aa10aa6adc63308552f0e3d88bc30349308661087b09ab31fc40d24c87990e06926abc02d07a618126aac02d0f0e1d6a6a9c65b06cd2b96270831915c9354627081d49a9f138402c4a5582121c2c52a4a21821212245104d4d8212170a6a5c3ff0b1203b26a4c3ff030a2882583c3ff0d222c1a6a3c3ff057135161ff839a9a870bec1878a209a830bec1674d3f85f607f269ec2fb0431253e0598117129d24f6059872712792946059829314a134ee05985ae9a7302cc0e44d3790ce07ba69ac48702b62c1a699c487102534c619084e914a9335619082b719a9242e19086b5121534be19081909a5b0c840604d2b864217a2694c321083d349e2c381fb127934962c382e29a47161c3e5498989da0c244c44d2189da143c49e4bdd89da07845ee4d1f89da1f245284d1d89da211a68dc697043a0a1a68cc697072e0fea68bc69710f62a6a5e7c8970b560cfc0934c53912e16ac6298bce9a2b1b543ee8a549a271b540068a2096371b544248b1a93df1b5425989ee9a231b542d08b069a1f1b5438c4d0d8daa057264ec8fd1939342e3878bdc9a131f7c5ee4d078c8a2f72682c61717b9340e1528ae49a03077c4a74cff8842253a67ec10114a133ee2718a5099f3045452a4cf7854e295267ac42514a933ce04980ec99e31dec5104cef86863352676c061121533ae29e8b0699d31d344424ce7832620a2672c74501292d7e1cb80f6953b230454e4ca7886a329a4e3c7e9194f0db454a4b9596aa2e525b9cb550a522dcc14a847b007a28a441b4b6996d2329a60fcb49183d2e9e5b48ba6987f2d0c61f4bab967e2eaa5ddcb4314fe2c645dd84c5138d29f65b98a7c95432dbc5504abb96862aea5e4cb5f1791338e5b482ca96b32d641f24ce196b21b3a66fcb590f352ef659f847699a72cfc4184ccd967e150a554cb3f0ec533265b58576925b24b42174cdb969603c266ac93f0e4533665a581aa99af2d2c25d4be996e6114264fcb5f084d31fe5b9869e97c72d7c3864cad96be0462546cb5f05512a2e5b485d6995f2da439849eb96860de2661cb69089526f65aa834c98772d5445b4cc196aa0702515cb5500792ade5a1857892932d54267490b92160f3264bcb731189331e5a581e899332dcc2a54c5f96e602f2624cb6911a532465a18276989f2da42534ac396d20c9a607cb5f02e92f165b982cc986f2dcc2ee4a0996de034a4c7cb6f092d32ce5b485f2926f2da400f4ca996de1ae264dc9650ebd325659f87f8993b263436c4c8f96b2206a541cb590d052a1e587805a996b2d543154c1b967611aa53dcb3f02cd306649f842d164a0dfc09d84c517761c8c60c82f293c727f44f14a7793f629da528c95f037d29ae5a48a6a99a32c946684c8d96aa32325fbcb5517ed2dfe5a78b7e95332d2454c4c4396be310a612cb5f18492de65b98b7892a72d0c6254b0b936e2c2a5eecaf917b92dde5b98b7692972dbc4a54ba593fa2e925c2cb251775322665f8c889717) (q (ReplayFast.packedGroup 6 0x37946b284f1139a273c4e581a90dda13144f98ce51b4e346c5628dfd18462c8c2c08cab19c205043358c93196e2ea46b98e0f16ca296467d8b8319ea2534682856d15f630aa70dcc551c32386c6f088010dda369a70dca1d19622f2c6308e0911b21bb42628da71a3632565628dee98ab386449d8939143a32c45e58c610c7e31544918c95143a32c45e58c611076386c63d8889196531ee3768da6992b2e644ab8c9518f6245c0e64c559c3224ec49c8cb114a62ae41a88a1d179631843b6883b03b237ac5d18a1f1822386c70488d91342266c6f08b5f1bca359427889cd03521bb42628ce51b4e346c6338ac51bde2e644f98c5518b62cec6fe8ca71846249c5918cfb051a02946058a9117020d3c624894b01922dac6ad850d149d315650e8bcb18c22b144f98a5315720d4450f8ae715ee30ac62a883b1286305a62accfb16ca0a340528c0b17062cd451c850b187a32dc6b94dd19ae62e3c6e84e199c36382446c8a890dda369c6dc8d5f1bc213146b085df1962305465184f10352339450e8bcb18c218fc5d18e191732255c4f98b3b0d0e308c5918c5512ae28745e58c610eda18fc5298ab906a2113c65586df0c5a32544a68a0898ab379c62a8e13129a24c47054e1992ba32c45298ab906a237ac60a8ca309e206a450e8bcb18c22494672863f143e382c49a8e189bcf379c6464c779ad631dc65a4e13943a32c45e58c6105fe07646f58a1f16d61e3c6158af719222b8c5f4496392c6335a62aca1d19622f2c630876d16d6263a705cc951242374a49acc61048207644988935125e324456f8af71856132c6058405181d386650e8cb1179631840ec863f1bd62e8c50f8c95167618843778687124207346118931125e27dc5918a4f19221e3c57b8c2a9ba726844cd8dd29c3703ec5788a191426386c4b08bfd190e30543768e1914d9386e70d8e0b1c423052705c6ed1c36382c62a8b5b16c62a246b28b5f138627244e784c51a32384c6aa88cb14ce2fdc03a8ab29c43270c70fcc4d194638766338e1d09e1384e5628939176e26845e7892316b62d8c50e8bcb18c233ec5b28e13028a384270ecce50351386e705893918aa2d6c5b18e0911b2287c4d08a1d140a27fc5db8cb114a62f2c55c8c6106a21bb46d380991c32305465184f10352339463389c9139e13145fb87a900ea2acc6ad85e71012232c6158c0b1a362cd45e78be312462b4467d4e1998aa382c49c89a1176e35945af85df179d2abe5b2849319f62b345574de596be328c6f24e1796ca124c67d8acd1815384e50089ff1c2538560418a7a9bf3164c5d08ce09bb72ea431b4e0b951236e460a8bfd151236e460a8e0b1bb632c46728df918cd2ff66d58deb1c1a319c5fe4ddb9c1223645448db9182a287c50e8a531796328c27881a919ca319c62686ed1b4e13146b0807118562c9c6ed4e13813e31ac59d8cc09c23280c4ff89ec9c1f280c4ff89ec9c1b294c6264e0997462a1262acc55182a38247054d4d9a9a1ffa705c1a909e2328a704cce518ce37e46728a1f15e2339c07d8e09190a315460a8a490c7e382c6f08e0d12ba378a706c0fb1c1232c45d18a8511b2294c50e8bcb19ca2a2450f86ed1c1a369a6e9c6ef1ba538362628ddb1ac22c9c0388c2a9bb72e8c54288d915720d446338b631512287c50289ff139a27244e784c51ac2035c46580711816356c6158ab3166a19842b88cb7172e30946ed8a5913e635ca6edca1f143a376c68a4e0b81f638246588ba3150a23645298ab906a228745e58c6716c6287c50289ff139a27244e784c50dda346c6d380d7119601c46058d5b18562acc5938b3513e6376c3308571196e2e5c68a8d7314b23092527ca0113fe379c4de4a49943a31845e58ca3196213c40d48ce518ce31345248a4f1995315607d8a89143a35946dc8b5f1392273c6f0892318aa03ec6b28b5f1bc22a246dc863f12ba378a62acc61179632c426286ed1a3235545628c5516ca347c45d895d1bc538265788a891432287450989611b5637ac6438a53179631346308c670c7e33940d484f1194630546b28db916be37846f189571732131468c8ac50dda37bc5364de3924624ec49c89a11336325463d8de29c0f14dc7014e0587422c0c6824e03958a24ac67d4e0187d62f8a6ffc9791a0937f63e08887039937ee6088df59bea2e0a6fcc9c3189937de6508ab11beb260c5c04df392aa307a6f8ca0313fe10744f64def9256222467d4ded97022dea62ac9c316c628144ff80d7119637545338c25156631541984deb9432284c6ec4de9940227fc4de83f91291379e63b8d6a97db13c46268bed0351379660a8d649bc7245c4e34de193422edc4cd8d95979e240c48389091b29377e3eb8bf69bbb25846438a6c9bb727cc593879f0ada279c5c68dc49bb325846ebcc871801369e50c8da697ef318c59d8bf697fb33945fe8ca29bab31345574dd38c42271a6d5caf11432284c6d54d5595e228646ac8d54978728144ff8b39193d339e6738a19143a2f0a6e8c20f1415373e51b8057150d37364e089bf1a21372e5068c00997f32fc54885049b9322f40228b8b1a69371e2bf8aa89b8b11246b94dc39006282a671ca17190d299652e8a6519c52a7e4e18d30970f2f945c38a9f1a21370624987d7049e330461286db18e52fc66b18a9695832b045f84dbf8ab6) (ReplayFast.packedGroup 6 0x3894110814107d627b45b285df0b0237846f284f1035233946148cab1586145c5b38ce09ab731bc4f98e3716b6305c50e8cb11796318441d8a5315720d4450f8e0f1402280c4ff8b2713c6002c65b8d45192627b45b285df0b0237846f284f1035233946338cab0a2e2d64670875916ce0a0c67b8ac31ab6157c4048c0a9c6f28746588bcb18c21db450f8deb1432284c4ac8e371c1e31bc71a89f51c4a08846588a1d182e2f2c630883b164e25345b18cb316ca37c24a6c3a912b232c46f58a1d179631843b6894d152225c44c78b6b1bd138de71b8c2a9c2f31645544e35996228744ac8deb143e2f2c630876d1432284c71a8e0f1c2e32c450e89f31c4a050452984f1035233946f58c17143e2f2c630883b164e2f6467b894d166228e45b18c3d16ca32ca71ace37185530a66728c61143e28145b1878b181630a45b2855f170625c471a4bd992b228745e58c610eda294c55c835115222a845b6862d195621e428b8bd8929b001c50e8cb1179631843b68a1f1bd630445298b8119ee0d3c598894b16d6317a71bcc87180225bc3d7898e9c83390468d4e17943a32c45e58c610c7e2a246f28ca31c6230546dc4e2396ca24da597cb311b15381e66a82f29c832a3c6054c8d8b3a25e471a4c17943a32c45e58a1f1bd6369c7148c169c7338e46084e3595f6341260bcc171b4e32c45298ab906a228745e58c611bd62a2450f8e35191a2e6470d8e411c0e28746588bcb18c237ac50f8627185638fc5c18b39165d381e6058ce5035213c46518c151aca27d45d98b831c0e38fc7114e41991a2e646588a1d182e2f2c630863f1c8228746588bcb18c2305c6468b991c3624ac71a8da714a62ae41a88deb143e383c70b8c0b0c4e30ac4f98e251c7e2e0c51c8e369c7f25cc29b8e3d95f63412646cda71c1e32344da82a113ea38b2646ce35182e369c64689f31962369c50e8e3d1c7e2f2c50f8deb1c1e280c4ff894d1962369c50e8e3d1c7e294c55c8351179631847078a0313fe25c4712822113da2d942498c0b160634124a6cb83079627b47128220991b33940d484f1194630546b286f31c7537e64f680f50a2e37e271ece351962287460b8da714a62ae41a88a1f1bd62f2c6308e0f1512280c4ff8e1b1c7a27ec6468c2b164e189c14789e31816002c6728d4503522ec42788b831946381c60a8e189c6b369c6588a531c1e287c50e8e35136a0a844fa857f1c862ecc6698c5919e9390e4fa857f07ee334c6578e339736106271accb1143a305c5e58c610c7e38d46588a1d182e369c5e58c610c7e287c6f58e0f1c66390c7198cb1143a305c6d38a5315720d4450f8deb179631847078e3f1bb62d9470b8493079625346058b8316063412721cce5035213c46f28de11c62248c5ad8ddb16ca0f2c67d8b8315c625c46824e35973238d4720cce5035213c46f28de39bc225740a28de29c6b28746588bcb18c2305c70d892b1b4e294c55c83511c1e287c50289ff1c6a385c60587ed184a03a45cb863715160fdc52a8bbf96722efa6edca0313fe376c4f64e3f8fae369a719ccb1143a305c6d38bcb18c218fc7198de509e206a467287d71c6938f650e8cb11796318460b8e1b1b4e18fc5298ab906a22a2471e83491b4d38f66058ce5035213c46f28ca31c6230540c786f31aca380c68c4e3b927624e45448b5f1a32374c6f04e35943a2f2c6308e1b1256294c55c83511c1e28144ff8e171c6a302a71cc26103ee37d2711ce231a3138de59c8c3c9c6b330c632cc65184938ce6f081451c61386e4958e1a9c6337844ab8e2f9bc6378260bcda71bd632c450f8a1d1796305c71482a1136a32c450e8a531c1e287c50189ff13ea38941108bb119ee11246b8800b18b215fc6694e2d8afe04ec6698935972235c2646c973143a32c45e58c610eda28645098959190e30043d78afd1b0a263c6548757069e341453c49318f5e375a715cc2f13cd37ce50e8cb1179631840888a191426384c6f94c179b4e28746588bcb143e37ac60b8e2b1b4e28746588bcb143e37ac6088e0911b22a244988db91abe32346f08cb1143a2f2c630876d1746383c4b9895d028a2cec3438934926332c46f58da714a628745e58c610eda382446c8a89143e280450c89ff1426357c6b08de1126225cc4ae8145131e2dac59d8c870de626f460082950f5e30ac13081f71a2924c670787d70de62cec50089ff19820ea46358c27039e24c2715ce291962294c55c83511bd6328c27881a919ca28745e58c61143e383c50189ff0fae27cc712822113da2d9424983cb18162e0c58189711a0938a66468c109c4f0f2c67b4e25996e04ec6b84e23851e30aa559c9f313c532361ba843f1be924d66118b2313ee278c0058c411ad62dac4c74e0b9bbe1374661493192a6274c6574e1387de375a60bcc151b722a226edcddb1985293e59189e298932d6c2ed8c490d6232aa653c0a512e2341248bc9c3180d31ee0398131057a37da70ccd651a31301e6268c069c1f03ec7078e19138631346338ce5035213c46518c151aca37946f0893b12722a242628dd31a31383e70c8a891b7230544e18c4d18ce33940d484f11945386e566868b19f531567068e1d1945386670c8c551c36383c6f086ed0bbe369a707cb5b127624e46588a5315720d4450e8bcb18c237ac5d18e0911b2287c5008a0316be))))) (q (q (q (ReplayFast.packedGroup 6 0x378c6d58a1d179631846b28a531432321c4b08c171c1e2bc45098e1b1baa380c7078de3124626d469b4e039a322b147018def16ca29b41a48ba6924710746f1ca571b5628745e58c610c7e2ff460a8d651432321c4b08c171ab62bc45448a01140627fc5098de112ba36e46f189231c5e2d6c6e9808514da245c5578df89c632d946c54a57982e387c52b857f1c6227ec7078cdd167633326fec57f13f62c8c2de8ba5172233326d4caf11432284c6d44cdd982a2a246dc8cdd1aca346449d893914ae2f940c38b9f174a2c8c6fe8c5099bb38c452b89fb1c1e15fc5c2800b18b22cec6664d3793f615fc5c28b9119a535d65918b1d14ba35d42844d23964a2e144e28aba9a731c6c6b54e31883a295a503c9771b5d2e7600589b5173227ec7078a1f143a280c4ff8b7f18660f5467a8cd3140e2e725dac9fb167a0ac45da4bb18b3a2bec5ee4e119322252a5f6caf919fd390658e8e4094af305c6ad8a5717da177c6f04dd39246270c60b8a1f16b620044368917143a374c00582f31a8a324c7088e3516ca2a7c5d88cfa9ba724ec49c8c171ab62a245c28dd31a31356e5af8d651c4230525f6ca57143e2bc46738c85182e2a245008a0313862fb46f08d5b173238c431f85d30c6a34e45248d231a6e020460a8d651b7224ec66e8aa1001635146498cf9122e145c2278ce11c222d9c7114aa1927624e460b89c317da2a245c28dd31a3138c66ad8b991c62305c7108c1499f334944ab862d19f22a843588cbc9763157c5d84d5b982e270c5f68de114ae287c5788ce7190a2a244928d5b0c7e22ec69c8457149230546b28db9111238dc68f8dd515c62b445628d1913b60fac65b8b849ab7305c70f8c151ab5276e5e189db16f537ce1a78a0894af305c5448a5716b6270c5f68de11be6305c4e18bed1bc2295c5ad8e0f143e287450189ff028a27cc09d8c3d16b6280c4ff800b0c0e35146498c0713d930f66b88375087e2a7c67a859313da21a45fb4df39aaa315460a8d651b7224e449d8923028a37cc60b8a8918aa30546dc8a1d179631844e18a1f140627fc0058d4513da2d9467d8ae3159a37542af8b8312e234126f9cb851ba6346252bca1f15e2339c6428c171c1e2a2450e8a0313fe270c5f68de114ae27cc09d8df30c7e22ec6308a49179630546aa8db9124630f43eb89ed177e08826f9ca571732305c7188e211829295e50f8af119ce321450e8a570c7e305c6ad8e211829295e6308bcb1aaa38ec52b4bbf996e30966b88e3b86ea10fc6654c0796b6270c60b8a1f143a0f2c68a8e35010a301a71aca011406145c71a4a57982e270c5f68de11512292460a8db9124635947078a0513fe295c45d8c3d1c6e375471d8c2501d22e5c31b8cc315161fb41fb8bbf1995295e5248c151ab538ee0dd8e3a95b72b6c56c8cfe9743101c1308e42987b305c5b284931a3e2ec65668dd499f31b7c3168a8294a3294404049db92f2342a6d4c3ef1b51387e4e18e1e974f0a844e18a1f143a281450189ff184a2e9c3d489db07ee35145d88cf89c6f1a2c5668d1e94cb1bac53289df00dd27664ec8ab697272e4c6b649d9984e0faa5f6cbed1bc938c65448d651b722d7c7184aaf940e31345574a9993b22a6260bce0f1512287c50e8cb11bd6294c5e58ab918c20d4460b8e371bea30ac61e8b9912622d6c2ef85811c1237845d08cab19ca06a42788ca3182a36e4653857f1706295c5d54e09943a32c45e58a1f1bd637d46158b9912622d6c4f98ba318c2382446c8a0313fe2d7c6af8d65127224ec09d8ca7170629644f68221196e2e146198d1b164637cc6114ca795f6329a720c203186524c650c8a13126225bc6438c009263256450e8cb1179631843b68a19142624c44c74c3d943a32c45e58a1f1bd638dc6fa8c2b182e31843b6883b1822286450989730a3a32345488b81190e30043d78afd1b62252c35d8995126d37d6608856d0a1637d26f1ca8916be378c5e64e37982e38dc5cc851d1c6e2e6460b8a1d19622f2c630883b14a62ae41a88deb143e30447078a0313fe30f44da89fb1c8230ac6468a9117062e0451c8bf5182a328c71284f104420fac0d48ce5185232cc6248b650dd52fd650f8deb143a32c45e58c1118c2305c71b8b991c8230ac6468a9117022e0c61e89fb136a383c5448d651b7222247018d19167a002c3038c59172e15fc5fa85db19a5390661e89fb136a383c59389e3001631642bf8b3b155130f671b8b99182e28746588bcb18c220ec31f8a5315720d446f58a1f1c1e356c60a8ca313e6389427883eb0352339461e8cb1143a2f2c630863f1c6e2e646ad8c15194613c40d48ce51c1e27cc71283eb182e294c55c83511c12236459389e3001631047208973196228745e58c610eda2e8c50c8a1312ba263c59d8b6b1ad6321c61183ef180139066f08d5f1112386c7018e40987b30ac6468c29170632cc51c8b65080a30f26adca891aca36e45af8de2987b30f459c8c0a97eb2e6460b8cb114a62ae41a88a1d179631846f78bf515a22f0e2af8bc297eb20ec4448e1b126e1ac45fa4e379c1e38dc5ad8d5b13ea26d47164ba1936a27d46588a53143e280450e8a0301062eac6698a390c1a2e6c67b8ba11c6b1d645ac4d5b9c6e2d6c6378c17143a32c45e58c611076294c55c8351143e37ac7078a01140627fc4f98d5b1856) (q (ReplayFast.packedGroup 6 0x4445cc8955168a2f94601813b164a2e1400588eb18c62ad45568ddd18ba04445f28c03140227fc3eb86f3187e2dac4a44ddd9b4e37747068ac1143a2f2c50f8b6b16de167c0478c2a958333a45ef87131a7e317417f8a1d1796383c5a28a1f16c61b9c2cf8ac1181a30ac5888af515fe336c5b88bc49a7f2cec4a94b6f940227fc59d89bc987f25546748bdf0e262cec61f4b95883a2e52709ca191426384a5cacb6f1729392e4bb8e4a972b27d459d8e0f168a280450c89ff142626d460b8b95001e31ac69f8cb5081a3322671c95b0a3a25cc4c74a719c3239540e649c3938625845388ce3190e28546fd8bd4997f270c5388bd5197e2fb46304d1b93862f525cdc9c3173537564e18dd4988b270c622490d93862432542ca851a35308e5d18c2299eb270c67a4cf7938633da698c9c31a6134564e18d149abf2a146af4c85938629c26b0ca851ac130866428c20989b270c6264ab993862ae272aca891272366270cca8912763662728ce511c31394e4c28987133939467078a8900ca366270fcbe51c3e3142503c8ef140d393e2a98d669b9f2a046e74e3d92e238f2726c2031ae5392e57e827b061a3612724c95519d129866ca8a609c8f16746824e4582b2278a581c30d159e10145828cba92132ca46b54d698b7a35aa511c96f12b21db408883ef1952085c13a8a6b121e2b6a4eec9dd0a11268e1a78ca8954b334c4d18aa493cf279c5118c5e99cf195429a8cdc9b6325bc57e8db094cf2c9c2e289e29b8b27cc6e24bab98622eaa6f2cde51bc12f565388bcb0a09314e6b189c1137e2e244838c5317aa366c5514cc19aae285c6434de7933e2f5c5518db5190228b2529ce0d18ce33940d484f118aa30546b28c5d05fe294c6ad8e0f168a2f946018a1d17962a2450f8a0113fe27dc5918b5b1b7204ec6fe8c331bc2002c2b18c4118c6346453688a91a46083c6f38cc11baa2f7c5b5878f16c622cc6158a6715fe2bbc3408bc4981325846ee894d17912bc65788a751792284c6044c21868a308450a8af119ce2f246ac8a7498432bc46738bc9184229d2542c8d917462a12483c907120622f44848d6897b3267c5eb8cf89aa7354c18a4de984f233ca6d0c93b1b4236626f8c9bd0fc228aa4a6cd5d1aae38b65068c8698930fdc5454bf395d62fca702c9791c0930a667f819f14d52fd64da84010542334a4e5c41d136a305c4e58a7a977f254c5b18c4e973b27dc5928b9d1152301e620872b157526a64da841d1779297e07d89f300860dfc306818718262e7c53b8a5f14ba26a466a4c3d880202e466649db978e2a725e8cbd11a2d258e7208b1d12c52b8e4f8851f0892369459182fd175a304c475885914ba35ca71bca39164a10fc1e58b3d0c0e23ac6c58aad14fe30326c4c13b19a22c946c44cbd9ace181a59bcb371acd366e09d80fb1b3533f6032888919f9388e57e8d8697a32f446b14d3793f634da6a1c9f71a85344e46788111a2533e66da8a609b3727d40f5851f1646366a517cdb5154528ce5198a2f00dd28264b9851d1411350e5918d4295431b3453d4cdd8d9a33326fcc9fb0d9a385c7204aaf824a1bcc4a94c6d988231b44d380191a91350e619800b11d6310463689a70032350a6e9c9f11ad9327e6568c9f0a1a31ca717cc8114592df658f85b91819317662e898516f926a64d4885896bb23cc5cb860d1a5a327c5ae8cac9a9b2c8c4d3495792ae332c3b685df131e252c4b8896f069e32e2674caeb19d1301615889f517c234da674c81914d52f265e48ce519d2319a4f5c9f3164a2f7c5f08e4111d62ab455a89eb162229525b0c51f1ad927162168b85138a254a6dacdb512122f52674c9c31899369628f8a6c9c0f1bb47038c7897932f246748da4972726d420e85bd172629ea536cb2314d933a66408bc7180624ec5eb899f1ac62e246da8a6115460dfc6748bab13ea26d459d8887153a147c07d8b609c87231c7214ce9933e315c5304c5d98c2115c1a28bcb18ba33a45238a4d130e30125bec45716f924165178a31199e35344824da599023692536ca6d1b3d2e9e6b68a6d850a282a6e0c3491b812d865918b60924708944918aa89a6f26d41128c17124731645928e03801630ca60bc41d1549385e70b800a94ab16e452a4d89938a303256bcad71b1130760758209121536966d28a96945b2e246d28d6293df28cc51689ee97932f2460e8a97182e300a6bac3f706ea2a2a5cec8a91b3d34a632c828d1585271e45e89c6983b32045e38c03183a2f5c4cf8c5714c236d46b18b8894ab0b445534e278fce2eba54cc7e713e210b428f8a9912a52a2e657828915152f2664089df178e300c5e48c81178e300c4da857f13ea30745eb899f036a358c5c48db5154619545548187173e2e125e4cd631a2d31d663082410bf231d465d8bc915fe32845228c2a9c8709e44854d0392f626046814b9b8afe26d44fa82a119a62e6c20c8e431c4e330a54bcd63152d36d66da8bd4957b06d432a8b43157a2aa24efcc81183a2eac5c48bc71806358a5d5cdb518a5305e6408bc69bbb2bc450c8a131bb9378e2b18de094af25dc6c24e0f943e286450e899b1c1e295c6d58a531bc627ec60b813b0afe26d45d5841d1bc52eae5d58cd313be28e4306818718b229546948c13173e2e746ba8d709c370a3467d4c179512295c5fe8c151b72) (ReplayFast.packedGroup 6 0x383c5a28a0313fe26d42bf82a117662fd45c1860d11e631646098a9f175213740218a651c8e287450f8e0f168a2f2c71c8407173529966158afb1a0a2d945324a899c8e319c5cc8b9513e22a2450e8bcb18ba383c5a28a1f1ac2369c4da857f05422ecc5fa8b830c1a38fc54f8ba11855369e7078a851c8e319c5cc8b9513e2287c50e8bcb168a37844ae81451c52293c537800a97ef1f5c2038bf694df391c6338b9912e631743b68a1d1796287c50c8a13131e1f5c5fb8c87080e29bc6004e47972a27c47078b451c8e369c6268c671732391c6d38be5182a328c27881a91676339428e8973172a27c462e876d10762ae41a88e0f168a28044d08a03176e266c6ef8b9513e2248a6efcb85001623ac6208c93155a377c4c7894b14f225745b68cab1b2a145c5398d5f16ce274c4a08bbe989b2c8c09d8c33001631646268b9513e2383c5a285bd1b8d31366ee8cc897cb2e544f88c0d1ca21c6c4914e479c1e2d145ca89f11646315460a813b1866002c62c8b3b1c8e2e544f88d5b124637844ae8be49c8f378c6e3c9b51b8d248e09d89b50afe248a53cc51d18ba1db44a589731432284c643803f180229e45808e4698cf319c6268c6f172a27c450f8a1d1796304462e876d15720d446a28a1d179631bc5ca89f11c1e2d1450f8e291c4a35041108d3c9a8b369c6068ddd182a33246518b29170a13c40058607035235146208c93172e343c6728ddf13da2a3c5848c2b178624c468a8b5b0b0238d465549ed9b4e256450c8a1313da2d6c52949ed99ca2e544f88ab906a2280450189ff13da35e45218b81069e252c2c08cab0a2e2d643c48ba69bbf2e545b588a9121134f67078b45172a27c4591813b186623ac69e800b1882280c4ff899b174e1f5c6ef820f093627b422080251aee381a6fecb951c1e2d1405c8dfc94a7263c4b78dd698cf15fc5ca89f11c1e2d144da8b23174a002c62c841d19a539467288a88989b25645ca8b2318aa30544f88e0f168a04ec619800b18b22f946f185bd13952f965f28c03189a319c67281a909e22e5459189f11c1e2d1409d8c33001631045d3820f17be294c50f8a1d1796317417f876d1152348c4848dd516d61e3c6158aef15fe325c4c7887f12de25c465c4e1f970a378a706c8a9121138766518c4d1c392e565ca8e0d1962356c6f08e1f03720a2c5388e21182938365ca8a891c1a2e546f58da7181a2b0470c8ce3184538366ad8e1f1c1a38846f08c67182a33946dc8c57037229c26eece0f13422edc4cd8ddc99c731743b68ce29bd737ac50e8bcb143e38a46d48e1918ba2b0455c83511432284c6d58ca309e206a46728e0b0692302c5038c87180131260a2898e9c17383c5a28a1f143a1f5c7058ddf079613746248cf49b572e5460a8d6516be36ac6f04d419c1e2d146a04e199c322e545f289bd19ca06a42788de519463054628828b14e126f66338c4d137a2c946338c4d1c322e545448e13184635946dc8a7116be2fe46f049bd972a378c7098c229bbb01943f58ddc9c332dac50e8bcb172a383c5a28be5143e28044ff8e1918a2308c70f8bfd181a378c6d38b251c521bcc59d89bd0752309c65b895313a235ba6d4cb951846303470f8da71bc6383c5a28d4193e638945b44e19972a26845db899b037236547098d5a9bbb357c6ca4de39c1e2a246b28db916be378c68c4ac195122e547078b4517ca287c50e8ac1172a3772560cc511846387c5fe8d651b7230346588b5f1b4e2f2c6f085631a3227cc7148e2516d310645928e0f168a287c50e87d70de62da45604dab83720a2c5384ddd943e37746d58cb11842356c6f08e191bba32c46ad8de1143e36ac6108b9912aa383c5a28a19181a1fac60a8cc9149227cc09d8b85164a044447582f3156a2ab46a08da919d22afc3898d3f0b3e1b9c4598d8916222a9c66d849b14c6360270ccd551b521f5c7078b45151227cc70c8111149230546b28db90ac634643798b25170a2da45cf8ccb0fa635d270ccb9912aa2f946018a891c4230546b28e191caa313460f8c671a3233945928b85035223ac2788aad187d298e5318cd49bbb377427881a919ca319c6268e131bba13c40d48ce518ce31346ed8da7143e28745e58deb18ba044455c83511c1e2d146fd8ddd09e206a46728c67189a376c6d38deb143a2f2c7078a89143e2d8c5b78c2b0b3e32d45798bc4996b13c40d48ce518ce31346f58a1d1796287c5cc8b6316de30ac2068c5d022225545358217167613c40d48ce518ce31346f58c5d0eda28745e58e0f168a287c50089ff13e637d471283a9196a2d6c4a54dfb9bf62e644aa8ce9181a305455f82c91bd6383c5a28a1f17da2e644aa8ce9181a305455f82c91c1e2d144d08bb7133619640328d95199238244f98bd497db357c6f087eb199227cc6fa8bd49bf730ac5b7808d0f162cec6648d2318152f566b888eb155a34fa606ce0f151235946dc8b5f181934fe3898d3e9993383c5448bc59ac22a14606c6591bc12dbe62e82ff1432284c57a8be9190e2bf46004ddb89e206a46728c67189a37ac62e82ff143a2f2c55c8351143e384c6ed8b630692101c6058c2b15ea2bfc5f44ddb89e206a46728c67189a1f5c6f58a1d1796383c5a28a1f13e638a46ed8e2507961064560cc4919ed37766f28a89194630546b28e0f1b72158c68c865918ba))) (q (ReplayFast.packedGroup 6 0xdfc6308ddd0a3e367c17e8e4314e9389e09d89f318f2002c6208c591c4e2d641bf8bf51b4a2ecc7198b59117a0d446168c3509e2328c6288d631712345c3778baa9c4f2ecc5e48b5913e631846eb8e3306a230b461a84f1194637745538d591c4e30646288a9d178e320455d8d5707ee332c2168b3b1c6d2aee6728b59117a2fc456589271ac62e245c288eb155a30645b384c5027638cc1a88d37024a2aec5d589c5181639445b1828d14a234a256bcad71635312e2948a749a0313ec4e54b379472154c59b4d1d99522c46569890317fa15944288d27124e329255ec9f5136a2af252acc9317d12df61648b7d16222952557c42d155d25d65cc8959181a2b5458089751b1a019c68e8af91732263c6548bdd08a609d43788d01122a35f25edc07115fa2fa2587cb0f17b538e651887bc951331846eb8d590ada142c6654e4f946e2ccc72749bb9bba31844088a7497b7181c5ed89b713762c6a679cbeb19e52fee5d98dcd0c0e2e125accbb31c660d446168c3509e2328c5ac8cb117f6373430a4d418f5e30325accbb31c660d446168c3509e2328c60a8caf122e2cec5ac8de098ab0fbc6064b599766373447989ca922f2ecc7198351185a30d42788ca3182a35945af8bfd051606e44e349cb93ea272a5f3cbb31c660d446168c3509e2328c60a8d651a3228725fdca0313e22fec4018b3b17cd2fee6308ddd14e9280e6ee8c611403053453a4de1976638cc1a88c2d186a13c46518c151aca2d7c4df8d5b938236566ca8aa29493363431c4c9395fa3032578c98f12de303269acbb3138226fc69a4e518cb22fc249ac95f126938ce6ee8e329b1310b46c44a1984f6284266ccbb3138226fc5f78a93148228f416482d1066e33626e5cdcb179130365e48a0f18c230345538c0098732ecc4b08ca31c5a30e2484cd5f15362f343e088871862271a664c7c1110e271a719cc611a3533366b18b891a2e1bbc5d549358faa04346c78ca493af1bb43968d7093cb14d437982b1017227924eacd651a3233e2657c9391b3130e661c84f093cb27ec4f28caf13aa275c49a8ccc93cb137431b8c5913c930862fc8dd7184127965d98dcd09f60f845de89e519b936b66618e331b5937666ec8bc89aab321c6424e1d976632045168bd89c8f261c4c68dfd98c2332c6ac4cb198a2358c4e089bf171228ba6cccd99143b27044df8a2e9437314454b4983930e260c5238a1b1705287e6cc8cf89b07360c6804b699ac62e245d54e1f976604446308ddd1a360d446168c3509e2328c60a8bfd0faa383c6934de398a2358a606cddd18c2283453a4bfd976631846ee8d1b06a230b46d08c3099f327044df8cf89bbb31846eb8d59148e29346654e0f9b32241a6ebcbc912c2372e5078aa71b9629d26accd5918412f2e5218a45191630826acca1b142e29d24d9c0651bdd32366468c611a352a8627d8aa096af34345d48a310dd5327e3d4824b193d285650a8a17121a25846158d1a921b28344864a95975636d414581b91529364e46382791a95258e4f9820312c536264f984c51b1133f64958ac519f934e659489f91a71271e5c589c6926724cc6c94ad793762b5a518ca3113662d5a53aca7517963562553cbcb0a0938de40f8e369b8f27d46e3492393e6248a6d6c9f51b592e4e4fc8b92938b13144e24a55963e295255ec3e11579305e4da8c169a4713146914bb5844a2ed26f9c9591be539164fd8e449c372b3470d4d37856234da6d2c9f11b49370e4f88dc2949f27dc5274a6d93ee29b2720c9f31c81367e4fb8d9e9b6730c46d949b9937226ec5534e2d990a38b44864a119792284450b8dd6941f2f245078a151bad29d653a8bc997662f225cac8eb185e317a5d9cb3b17662e544f88e0f168a371c0c38b9f1bb92ece5ca89f117662ff460a8c0d1bc6387c60482f3196e2da450f8a1d087e0dd454f4bb3976632c46fe8e471c3a3052723cbb3172a27c47238d55143e28746f18e1f05e632dc6648b9513e20dd45b44cc9953e10fc5b44dfd9766391c6fe8d549bbb2e544f88e0f168a2c8c09d8c329c8f2e5472389f71bba33244848bb3143239444b78d5915e139465d98cb11c8e37746648e51170a002c6498b99143e30846068c1514921db47078d5b1bc20b1c4ae8a0114062fec5b6862d122e145c2278b589ca32e5472389f71bba33244848bb31962391c6068e0f1ab63784163895d12e6287c6108c1514921db44c7490991522422723ce47182a394462a8b949c8f2ecc6588e1c92132e545b589091882002c5c24bb39766391c50e8bcb143e38a46a04c5593e21c6c4914bb39766378c60a8c551c8e287c50e8bcb18222a246158e391896287c50e8bcb1c8e2a246158e391766378c60a8ca309e206a46728c671732317455c835115220fdc5028e051815312e5c08983170628e41e58b3117ee312a502ce0f168a28144ff84930c4e31945454a8998ce2e647238bb31bc6305465184f1035233945448a13172a27c455c83511c1e2d145008a0316b61e74655851701ea33840a08b23027632dc6194a13943e28745e58c1118ba2bdc5098a1f143a2f2c5d98e4718ce2e644b98c5d172a2a4471f8afb1abe34146f0818f12ba29bc0058b231c523712509cb8105fe1db450c8a13190e30043d78afd1c22325a5d9ce4718ce2e644b98b9513e2287c50e8bcb18ba) (q (ReplayFast.packedGroup 6 0x22f45698d2912c238b41a88c2d17ea13c46068d6317e22e2468b895f1a062bcc5768a9d17be35bc5f98a25117a249c593896712c23034507800b0c0e23ac1798b7d1ba230bc2038c991ca225343688d3100ca376451a8e3119f535be2898a770dde2eaa6e8ca2512ce30844c3898516622ccc5bd8dd917021b440af8d92981f303c6054cc5964e36d44fb89a6944b282c5dc89b3144a33145908bf31a522df47264a25944a2b4c4b08e2d06a230b45fa84f1187230546068c0317be2bb4681895f1b31282e6b18b89143926ce61c8c151aca365e68c8a1c9c9b27cc7264b7d964223ac65b8c2f16f933165128ccd19ca25847168351181a09044bf897b16c6132c60589131989289661c8c151b3230e460a8a2518122ee44ea8d29164e30e460a8caf1aca2d7c49d89c71a42300c4b08e2d06a230b45fa84f1181a16c44c0897d0f8218846588d97136636d4722800b1882282c5a38dd117be2bb46b74cc79236331a6e8c2031ba126ce61c8c151aca2d7c5304a25977230e460a89d5195e35945af89611c5a0d446168bf509e230342d8898112fa289450f893b1366271c5cc8d210f82300c6588b2b16262f7c57688db1adf0bc46634a25977230e460a89d5195e35945af89611c5a0d446168bf509e230340ec8b63143e24ec03289c718b61f046908ae715da32c46018db513e22f7c6948be11ba12ee62cf8b2d12c238b41a88c2d17ea13c461c8c15181a2ee45128b891b72358c4af8c0318a2251469484c51a062bac5ef87130a2635bc4758aad1676254a5f9c5ed0a523762587ca1d085a2c3a512ca1d085a13145c288eb155a2c3e59d895297172a540dc828b17152c4e4f98d2913fa080c6b988eb196e2ad46178b7d1626279c6ec8a37161d2c4e5898b330c7637645128c7c96fb259c4b08a0f18be2de459880e519ed2ee66da89f11c1a31043098db5165a2ee43098db512ce25845078b31166633d46ec84ad1a522de25dccd2918bd277e256826116f136d640888cf1bb133366668d29190228b45ec8ad3164e267c5eb8db515462f1c6018961181a2fc44af8d0313be131432a89fb13c6002c4758c41156a2ab45dc8b7d17e6276a4efcbf913bd34a64b38c21130e26142b6850b1bd933366408bc71806358c68b899f17ae28b46da8aa317b22b4c4b08c0d17e2257c6818af313b6366c6408a2d178e300c6668bd894a3321c6424e519642039464c4b07938226fc5834d71889227cc6b84e37942e35526dfcdbf142e35526dfce2d12c238cc3b6896f1a3630446158b811b621ebc4d188ef1731348647f8d63171233e2530c8bd138226fc5304d278a523552683cca3198204446018c511c922f7a578ce3306a230b45fa84f1194610cc27d8af092f32bec71389791c1e16740388d071a4e32ca5d8c97917612e3e5918dc5171e370a557c071186d33f67078e2717fa2f6c038835b1aa2349c3648cfd155e34843908dbe97b72bdc5ed8c0c95772bec5ee4ccb99022f1a52dcc5f14b631fa707ce3306a230b45fa84f11946305449c8e0e9baf31846eb8d5904c207dc6654af198a22da26f1cb2b1b8526265938dc4934725644d1497596721e046c54c259882367a5aecafd061a3632557ce27196622245f84d2797fa03446934cc198de389a693c0651a4d312e6ee8c6118952f266608bc89b432ecc6d04de79766379a4a6c94d1791344e5d98d129c5f2ecc7174d439766350a636cbb318d9277e5d989de9b9b2ecc6e64dc9976637226aecd5d1791334e5d98bee9aaf355c5e44bf5976630d2678cbb319e12f4e5d98bd29a932ecc6a44a2197662882675cbb319d530066008bc8960f2ecc5834d1197663442640cbb319012ebe5d98bae994b24a44898ca515c2326a5accd191529389e7138b59117a221c5d98bf516b2334c71389991c660d446168c3509e2328c60a8d651a322a525facbc913e637746308aa717ea355c3768e3b027635c44758aad155e2d6268fc13b0dda35c2669cbc91bba31845538bf51aae05645ac86cd1c7627cc4da82a119a6061c5cf813b1ae12fd65fa8b991c4e25546308dd71a3e31545ae8d171ac6300c612810d18d225d44c48067069e32a44b78c0c984b2ecc7138e3306a230b462a89b501f62d645cc8c3509e239245ef8b3b1bf12d767138b59110e22f268fcb5917ea19544914bf597ea2e141798b59085a0dfc6308ddd1676390c53a4bf59766389c5ac89991c660d446168c3509e2328c60a8d6517ea389c5ac888711792fd668c8a949c4f2ecc5ac88bd1c660d446168c3509e2328c7138b25164631446b18b891a2e2fd43778baa9c7731846eb8e3b1ab12fd65e48c611bae04ec5ac837f13e637745538d5901f62fd45d9845718c2375c6ac8e27164e2ac47198351185a2c8c54e8bc71902350407d8ce516b222f461a84f1194631445f88acb124e2c946b18d1715ce2c6458b806500e22cec6e38a550c72347c5b2828d16b92fd66ab8bf5030e2e7c6124b5d9816093c5ae4e279766389c0058c4118b227cc5ac88bd1c660d446168c3509e2328c59d8b6118a2358c5f88b8917f22eac07d8dc69c4f2f245d98ddd18c22a9c7138d57027624fc4f98dd71c660d446168c3509e2328c6ac8457174a30cc6b989c915122ac46a08de3173225645ac88bd12062ff42ef8af10aca2fe46934de397562e2459d8de316b2) (ReplayFast.packedGroup 6 0x2fea50ccd0716d628646fb8b2d0b3e31fc4a9800699072bbc6418d3512de284269ac959148a292c6fe82ff0eda284456a87af15fa36c4654898f17d2268c13a8b8116f62be471e8cff128624546a94c8392b238dc1a88c2d17ea13c46518c151aca2d7c5228a4b1bfa1db44b98a110f5e2bf452b898f061a05145304b2991522ca451e8a3b0b3e1e3c63f8c831ad5254e61384c512a634d25a5c3ef14212e2e5c58baa963f2c7c5a58e3706a230b45fa84f1148228f45f08c7d15260bcc5c24a3f95fa09ec71b835119ca29145258dfd147628fc5038e4b14ae302c6e48b5116121f147004be3947628fc5f18c4296d32bf450849859c6e0d446168bf509e2328c65849d9961227646214aa99882184c64c4db397ea13c46518c151aca2d7c45e8caf1b6526b64d689af1551299e51e8a3b14cd278658689e113d232c4628898516d1299e53385c51c5623aa4a9c42d12a52ef621683e112a61cac62c82a1136a2ef2557cca3182a35944df8aaf18a2221c5ac4aaf9ac62e2468b86ef175530e64f989618016347a729ca47149a2e045bd4add97ea13c25c1ca4314962e0a4abc9ab17e92f2e4b38bca9ab335644b389569bef37dc6ac4df592ce37d2714c9671c5131ee63d8d589707259c5c14ca1994235625bdcb7b1ab130464b38c109917322c6ac493392ce24ca4cec99d1ab12ac65588d589857259c6154c9580ca3252610c50b13e635ca6bdcb1d1c9937fe57d8dfe9aa71d9c19180991afa354c6bd4a15942a321c6424d5992ce17e46ac4dfd9bfa259e4b38c2115ba394c4b08c39182a30340888aaf18121bb46988cd1130e34a459d8aaf1812261c66889fb0dda22f45eb8b3d001623ac62c8aad19ce10b44a98797183134a66578cb115ea256c0478aab1a5227945ebcbd7155e30243768d3112ce308456e8e5318722bdc4438bb914352f5e5578c090dda34c44b38c2115ba394c61c8c151aca345c54d8bd71ac526163668aa8930f259c6108987130a0dd46f64cd1955e30243768d3119a2259c6108add1ca630e460a8bab1b2a2e2445e8d6318a22bd45dc8db89a63259c4fb8b23155e30244b08a0f1a622dfc0058dd918da35ac2de8d9496ff27dc59189671842261c4c28a4f16fe37b621f8dec9a630bf4620800b13ee2c8c4b38961141e293c5bf843f1a6136564e08cd1137e30e460a8d6516be3652557cc39155e26044d98981187228b46298cb10caa248a4d9cd171ac631446688c39182a359468c8bab1b3626ca629ccd118a628b438d8add12ce30845578d031ca625847168351185a2fd42788c0d05fe25f44bd8bc71902383461b8aef1b3a2f7a629cc0318a528b656e8967184226045578d0319a2394c4b08e2d06a230b45fa84f11872303417f897d12f62eac5c48a2d1ac632046018c511c1a30dc5778bdf11523672706c9f719ca2c944b38c2115ba394c4b08e2d06a21e2c7068c0a9303259c6108add1ca6258460682ff12fa25ec57a808f192d2f5e5dc8af518a1340e6688c39182a35942628d1901f62eaa557c96718422b747298961181a0bfc4be897b15ee2aba668ccd1098a259c6108c39182a340c6578bd71a52348460189611c5a0d446168bf509e22b74729898115de2f7c6038a2f196126066818c3912c238b41a88c2d17ea13c46038cb1182a32bc5eb8d291a42300c59d89811b3a2f7a517ccd111523672603cc39182a340c6578bd7037234a2706cdd91152301c7064bd799a22c946818c3917f230546cc499f933e2f5c7178a2e97732b4c4b08bb91819334668189b3187230546818caf0c421bbc6944d03987230546b28961181a22f456989110dde340c45e828b12ce308456e8e5312c238b41a88c2d17ea13c461c8c15181a0bfc507897d12f62c945fc8db9152e300c62889f718da1cac0058cd1098a144c5878bdf16c62bbc61b4d039536257c5fc8ae71a0537660a680191bb124be5f583a91875359e02b8d669773257c5658d0295bb2b744888bb895bb2ee456e892f1a522f644b08e2d06a230b45fa84f11a42300c5ef898192c230342d8898112fa24646634d29987230546b28b5f12c238b41a88c2d1b652f665dc892f187230546b28b5f12c238b41a88c2d17b234a46da8bce9a5334a45ec8c39182a2ee45668d98979f24446d9c9c71b4236ca551cbcf154534a66948a2516422ee4568896712c2283c59a8dcf18be296c63f824b0f5233d41378c7314b22a325eccbb9122222f26dacbb915ba258461c8c0d02222dac6da8cb112b62aaa5f1c42917c534a60038cb7164234a47264dcf966a28945908c7f1b9e1b446ec4a25977228945668961144a2ee461c8c151c5a0d445ec8c0b159e287a5eccbb919ca3204516891117b12b364978c39182a35945af89611c5a0d4449d8acb159a271c6058d2119ca332c6014a259772289448888bc944b03fc5dc8c39182a26cc5628d9897732ee45938a251a5227dc6628c4100162fc66b989cd13c52ee651288bd12062ee461c8c151aca2fc4628890918722fc46288c031772289445e8ad31a52266460a8d6512c238b41a88c2d17ea13c4606895f1a062bcc5758d1917be144c5f98ccd14ee2a52666cb27199a33944b389611c5a0d446068241141e25fc4bd800b0c0e23ac1798b7d1ba230bc5b18c991ca21b446988dd9146a362c5438b6500a2303a5f8cbb9144a)))) (q (q (ReplayFast.packedGroup 6 0x14dc50f4d099a12326c6e54d0b9a6e115c5e58b7b15f6350471389730a02342c0c7898e9223389c4948ad312e633045fe8d91129d34de69b8911191633041bf8ae29a6f31844ae89511222115c5e58b7b191637745538e271646280c2248de11a6e16f45f38d6b1882002c63c8d570a3a2ec41ed89789223115c5e58b7b1222322c7198351185a2fd42788ca3198231446588d631712360c4a8895d15e22eac07d8a5f182d360e660845717962dec57c8e2712e638cc1a88c2d17ea13c46518911196222f44948bfd15a6360c6308d4115f6389c4b989131936372a488cafb15f2350471389731c660d446168bf509e2328c60a8d6516be33047078bfd128a256c57a891112b6251457c8e2712e633045fe87d51b760432488caab14d6271c49489111b0635445728c9704ae24ca527ca4f139a35ca552ca391c660d446168bf509e2328c7138cb118a2358c5c48bab136a03ec559800b0c0e316459784ff15492f760af88c710b136ee6dd8bdc954326d45504d0186fe04ec42c4e0393e6328c09d8e03147627cc6608ddd08ae351c62c893f02762c1c6a188bd06fe340448e8c151c4e25cc6608bfd1a822c446a08e2712522b4c4b98cc117fa2bd44ad8921126a387a490c95b1c4e25cc6608d47124229ac6dc8b4712be21640fa8b6d128e3472588cc511ac62a5c5c4895f175631244ae85651b1e2c4248ecab1164e2cc42858c8f1896181c4758cb7166e30bc6788c99118e289c42c492198b22cec60b8b8a992727cc0058c9308ae391c43f892099272bbc6a08c93192d24865588c8f964e142c4f14a839506323c490891d138d28f64e18e2c9b8b15b46e24a3b947628f471b8351185a2fd42788ca3182a35945de8c2713fa365c5938caf130a366c66e4caf975632bc5c48d191ac62f046288b0d13ee1e3c6db86151882184c63f84cb157933766cb8b271c6e0d446168bf509e2328c66e89af17922cec5228a4b1bfa044469a8b4b173239244e58bb30c1a336450b8d5506a230b461a84f1138226fc5f788bd030e2e7c5208187173e2e12520cbdf1806358c5c48d1714822c8c4438a9c94832e943778baa99bb314420e8cdc930b2ef471b8351185a2fd42788ca3182a35944c28d9713f62c9c4fe8b3b148228ec586878f1ad6185458d89b713f126be6cb8b27184e2ef471b8351185a2fd42788ca3182a35944d78d970b8a2c9c4fe8b3b184e38dc1a88c2d17ea13c46518bc1155227ec0ac8e4514ce002c303862718b2278455e49af9a3226bc5d589fb080e299a554cbc11b2e2c9c6138e3706a230b45fa84f1194628f451d8bab195e2e246b18c510f1e27dc5548db699bb309c6b18b89175627ec50e8b3b01f62e945c88cdc9b2f365c6908db3122629145258df71bfa36c45084d97948a292c6fb8d97178238dc1a88c2d17ea13c46518c511646254c5f186cd0a3e2e4a5f1ca45149637dc6cb8bc11c6e0d446168bf509e2328c628895316462da6583800b1749254e5228a4b1bee38dc1a88c2d17ea13c46518c151aca2d7c6138a61122637f46d88a109b2f26bc5de8bd11902339468b8d631806309c71b8351185a2fd42788ca3182a359468c8bab1b2e23cc0c38b97173e39045ef8aef143a2e946cd8b1718a2254c5b48d0716c62e645f18b1f181526be6138bbd1c6e0d446168bf509e2328c60a8d651a3203ec5d54d97984e2ef471b8351185a2fd42788ca3182a359468c8bab1676371a5b4ca45149637f417f8b6917d126164c28d971783221c3e08db293f327e4595878f178235ac4d78d110c2932be71b8351185a2fd42788ca3182a32bc6138d6516be26fc4e08aa2957b2ef45208a3b16162c6a613cc27177a2af471b8351185a2fd42788ca3182a27546b28bf91535309e5de8abd1a2e358c71b8351185a2fd42788ca3182a2754591828b18a12af637786211b6738dc1a88c2d1b652ef65de8abd148a292c6138df7165a36bc6b18b8919f237f46ac8b99167e29145258dfd0eda268c4b78a10967f2e045bd8ca7152d2af63798bc89ab329145258dfd14220c346d84bbd948a292c5968daf1ac62e246fe876d177a2f246ac8daf1ac62e2455e8a1c9ab32eac6ac8c4917312ef66d78d63171228743df8bbd1b5e358c5c48a1d085a29145258c271bee2cb467c8e3706a230b45fa84f11bfa1db459f828b18922e6454c8c8313d62a725decbab0caa2ef2624c95d12e63122613cdaf1ac62e242cf8c27165236bc6b18b89143a309c2cf8b2d148a292c69a8b991ab22af45d54b2997922e2c3df8daf1ac62e2450e86551779309e2cf8c2713e22ca2613c985024a2712596ca45149628443d78df70b3e29145258a110f5e37dc5968b6b1b5e28f451d8c7f000e11ec6138b871b5e358c5c48cf916862a5c5fc8baa9b5f38dc1a88c2d17ea13c46518daf18a222a45d74daf948a292c6d78df714322e646018bc7190237f4088895b15ea023c5558a3f142136be50c8b9912e638dc1a88c2d18062f1c6408ce517ea13c46518a45149637f43b68b2d0b3e36bc4f88b289b5f31444ad8d3517922d2c4c788e70f7e28446d78c0b09262cec4ec4d3592b625cc5228a4b1bfa1db428e8b4b131d2c7e58f895384f6284258fca45149637f45038a10943328644548bae943338dc1a88c2d18062fd42788ca31496291451e8a3b18a22cec50c8b1f05a2) (q (ReplayFast.packedGroup 6 0x14746f94b03985a0d445b1840709962c0a6f7cacb1bdd38be57e8a56944327bc5104c7596c6167c3e28c749a2714744b9898e98eb31d46054aa39962346a581cc45160626aa4b0c961184527064e089bf154535366898d4c947731442788ca2991f25644c7490b885a0f5c4854b958a162e546474a57861a295a612c14d1aa9258628f89f11c5230944b04c3b8866390a688cd011a2139266aa8c411c922b8461d4e499846200c5364c3b967630ec45e8b069877305465184f117ea2e647168a071356318c7258a151a4e132c1278c3b0fae256c4bb8c44937725bc5cc895915a636c43d78915195209d467f4c4995fa1ebc5f44a89951231226ffcdff1a81325664a8d4093472a244d14e3d9c7a3502581c9bb1605295e52b8d409c97392c6a04a07940e35026d8cdb11a8128265448a089c4f389c7244d139476344a70dce1b1a81350e51d8d4298db28ec6364adb95b635026f9ca891be537d651d8df49c5328ec7144ca7994e35026f7cdef1a812a7e51d8a9e9b0b36146a04cfb99f63502605cc0b1c5d33d651d8cf499ef28ec67b4d1594763452678ca3b19e12f4e51d8bd29a9328ec6a44a219476288264ecc9d1a8132ae6558e2e982328ec60849cd939a29f267fccff1a8130ae51d8c2a98b72ac462d4a6b9c4e29aa555ce2715552fa64e68be896ef27345bb4c97939a325a65dc9bb197532465588c9096572cac6274ac396562b0a4c7ca89131d32ce5958cb2926f2cac49b494b9512252a654ca891951259e51d896717661cba55bc72b0c262adc53f89e6923f247c6a78d7c923f247c452892c95c30fbc716490f9a8225bc5cc895915a60fbc4898d85121e2b7e56f8ae112d9393e2f68e4e9c5f33947174c219476394c6108aa692db3504713896d12d230a2697cd2f1c8630745ff4e2f9c5e379c4cf8c8101f6366c4ed8c57030e2e7c5c2888717a1315e59d8dc69c5f379c7178bab18ae320454b8bc71805379e45e8de6994328ec6158ca1147630ac4c58ddd1bed32866508a47154d32c65238a4d14792ff66a08a511b622432707c7af1c5933064e18e2c9bbb29345534c75959e31d24ebc9f313ad30866088b8397062e026e2ca3b0016371409d8c2119e925de5cc897715122e6428e898e9c6722f45058ca318a131865988c98939b0bfc6a04a898eda3502595c83b1a8126ee1208d409c4f04446a04ab183b2350659d84571a822ac471389bb16562a244fb8d6b1882002c6b989cd08ae35045588e2716562a244f14e279c4e31844b98e3306a230b45fa84f1194630546b28b5f1bba2a9c6608e0f17fa32c44a2895b18aa363c65884571a822ac47198351185a2fd42788ca3182a35945af8e0f17fa375c48b8cb11c1e2ff44888ae112be361c49f893c9b0f31544ad8e2712e614044c788e71b0e3032488ce27196231544ad8973122214044c78ca916b6239c3ce83ab1c4e115c6a08ab11bae31846588c5512e633046ee8c0d14ea35fc6c38e4715d22cec51c83cb080e2cbc5b94917938e1f0448b89d513ca29826c7cd570a3a263c2b2885100ce14046c78c69129e2b6455589c7194a372a4a7ce2712e638cc1a88c2d17ea13c46518c151aca2d7c7078bfd128a256c62a8911129e22f44e3892514162aac6f08c0315e62bac6028be6971734645c54cb19c660d446168bf509e2328c6288d63196222f422b8d411562312c5938a8913e637f422b8d41156237746308dc5196e29d4256815f118e37a26fecdfd1c062a9426286ef1a2d35066308e3306a230b45fa84f1194637745538d411796391c711895112ba256c54e8e1d18c22f2c7238d411c4e25cc6ee8aa717b622f46d28433140618545f58b370752300453a8afd16ba09e431c8a551c4e2f6c45e8c611a8225cc6ee8aa71796391c5aa8e231406369430a8b3718022d7424788ff12b6257457b8c1a94ab325c52a899116c6252c5ad8a2a953b32c46288a9d1ac62e245d589b509f603ec6c68df91c0631645ef8b251926345c31c8cfd1aae38ec61c4d8d883a2a825edcc611c4625744a88bcb1c8e35047198351185a2fd42788ddd154e378459185bd1406380c6b58159044a18546ab8be7166e2f6c6008d8d0c71387663088511b9636366308e2312b625745e58e471472350471389731c660d446168bf509e2328c60a8d6516be377457e8b5d14ea363445e8e1d14c22d444778cb119ca26d420e8a031646302c4018dc30abe2e4c30a808316ad388e5e58e4718c2350471389731c660d446168bf509e2328c60a8d6516be383c5fe8ddd1c4634ec6c88ae115b229242b2885100ce34946a88be9192e2d8c5b8887f132626446068a751b1a2d745a888e70d2a23bc45e8e1d138e2a0c5058ce51556300c4f98be11956302c6288bdf1006113c3d684710abe2ce45018b23195a083c4f887a907d60cc46208d471a66374c4d88cd7137226946694cad995a252458b83a917d62e9a524ce231b222b645708bcb1a82389c4b9898f1952239c4c88c0d1492325a711cd411c4e25cc280898f11ce388c6064d919b22318456a8dca9b23330471389731c660d446168bf509e2328c60a8bfd1b2224444a7892b143d2f2e6308d411c4e25cc22b8bcb16f62bec69b8d0b1a6e115c5e58b7b1a82389c4b986bb11ce2aec428898e9a17342c6848e3306a230b45fa84f119462be44888e27182a) (ReplayFast.packedGroup 6 0x32545518c111376256450f8a151c1e346c6af8d55121a2b545cc8dcd192a285470785df1c5a25bc6474dcd988a287c64a8d1b1b992b5656a8afd1b6225bc4e089a31952263c4da841d176a30845c08275159238f465f8af71286354c5f44dcd93e637343038d1e971b2e644ac8c95142a383c6128c231aaa2bd4535890d042e25bc6544a1f917a325450a8e0f143e38bc7164b8b9716242250fc9bb117929de09d8a7693772e6464a8a151c1e32146aa890d12de268c6108af9137532567168c95143e2c9c5c6860713e635cc35f83d5169a2acc5a2898908f619ac5bc85c916c6349c4838c45138625bc4c58b3119322dc45148c8518420d3c6f984bd193928a66aa8907188a28a46428c21158632cc5b380c90d622d6c6238cdf19552e365bc8d27143e35547168b8d1662075c4e1898902be002c6c98dcc971b349c6aa8ba91a1a32545bc84cb0b3e2d8c5938a1f13fa241c6228c2513e631bc5c68e4d147a262c51c8b2f16ca2c2c56b89e913c6352c36180d91c71352e6a58977117a37326a5c9f3164e32640038cb71ae61afc18f8d4a93c738b44b78c9512b22de42e484cb0b3e2d8c5938a1f120e3114612800b13c62d146428c2115860d3c0648ca9188e2b844b58c0b18462c1271cc7ad1c7132565bc8e2d1732132c6128c95182a308c6518ae109e2281c4ab4c959ac6241c6228b990b3e309464a88bd16062ac45fa8a3a992b2b2464a8d9896f3349c50f8b2716f211ec6aa861318c62cec6f882791b99241e4f98b27143e101c6938b79000e32dc37689e2921324245e6890694871bbc31089c697e337343038bf0984b30945218b23171e32c46208dc4971f378c6aa4a4390223552612ca151c5a3094521898b1c1e25bc5c788bd1c5e2e644d18b8119112e3e6aa8bab1b9a1852612ca3d1aaa287c6128b8e971b2c9c4c484ad171929ee1ac8a7a96f335545bc8c5f095a2cc451e49779aaa38b43688977159e2b724bbcd63194631444ad8ae11a0e25da582cb05159e32ea726cb270da239345c6cb8d193137be64a8def13a92b764d58adc943f346c6fa8aa2927324e45fa84f09273240c6518c149207240c49c8a1e9abf282c6af4da19b4230c2480c9011275346e50a8aa3190a346c642899517ea13c46518c151aca2d7c50a8e0f12e62a245fe89f316a2294435d88e7121a38f44a5898f1c5e30844ad8e3314c226445918c25083a16f45bb8b631ad5346e5cc8e29188a346c5aa4995942a26546428aa3142a38a46228b5512de38b24cacb9912e632145518c2d1c1e2ff47148a510d76239c622890d1c7a252c4c78afd140e38bc6108b6d007e26544a8895b135622f44c88a69165624dc64b87ad00e2179c5a28ae715de311c5ce8abf070a258c22a8c2519e62e9a4b1cc230bc2258c0178ac8973b358c60a8c511592200c5ce4b5592b2383c5aa898f134638b42ef8c211c7a329c378809915b2312268dc96f1c59247e4738db11c592b6e4b9851d131d2b664b78db115b225644c78ca90a3a09d44dd891f15b5359e64a8d9895032a046b34ac99aca346450e493b9276287a65dccbb15922752567cacf03062c1465d492f8a162c9c4f9813b1ae62cdc3034b8b97163326505893b12723322505cb5f14160d44616892e97132e246b24a0b94162d7c6588d1b1aca1bb45a78cc10e5a0fdc4eb800b173e2c1c45e837f183233bc54289a5110e25824ebcb4f198232c468d8a0b1c52275a5a7ca0b16be359460a8ca309e22d3c6588d1b1c5227cc5ca8bf5148628e47148cb112ea36fc4d54b958c0e347a5a7c6ed1962346c7148b271a4e101c5a78cc1166227cc5ca4b4f964e2d3c4758cb7185e317c4ef8b3319e124be5fa84f1194630546b24a0b96be282c4978ca309e22a5c65184f117ea30b41a88c4518da328c2788bf5185a0d446588d55190a346c64a8a85098a249c5928c2d06a232c46aa8d1b117a2cec13c8e49142a167c6938df51be2318c55b4927960e249c50a8c8d14fa3082636c9f3196235545af8d6518da2d7c6b28ac5118e0dfc13c8ced117a2b2c57b806500e2221c6488c2316762d046de8a6c99db2a145c2842d024a2e7c6764ac5937e24ec49c8bfb150a2bdc562806500e2316c627891316e931b650a8b271b8a2c1c63688bd121e308a54bce2d06a230b45fa4a0b982a35925d5c9f31646200c5d34927964a167c6fa8b3b156d39261868db0925f2d7c5cc892f194613c45fa8d65185a0d446228c95150a2e14724800a925f2d7c60a8d6497132e2460a4d6b925e35aa601cc031ac52e2656e8ca29ac7358c5c489271756282c45e8a970dde345c5928bf8924f03ec50584fb117a2a5c493813b1ac6248c68b86cd13f629fc1a889fd136a26a430688f3001e061c62c8d2d18d62e7c53b8ba5162a2c5c58c8b2713de355c5cb88bd124e2b1c6e0824f193e2d9452c8cfb1a2a01945d94d57981626346ab80651c35355e6ab81831299263621f83751a292ece4c68bb29aaf355c6508db112992ece6ab8ca11c7a3082491ca0b0caa248a53fcd6314fe345c5d98d6314fe345c5928a0b117a2e245d58bf9152d29fe6428a7f1ac62e2450588bd1676244c3778bab136a313c6508b2713f6282c07d83e11c2e278a53fca0b117a32146588d1b1bea32844898c4e9767282c32a8922989f36c47164ab187de256c4bb4a7d92e6))) (q (ReplayFast.packedGroup 6 0x287468c89bf13ea023c4fd8bf509e228745a48d07163a2e9450e89551a322bd45358217117a1b3427d8e4b0016316461e8a09129926664fd8a1d1a3226644cb8af5011e256c4b98a6b19522d1c6c68b6d0c1a23cc6098d1093eb27d46c68187173e28745cc8d1916922fd4278808f1a0e03ec72049bf937e346450e8af51b962bf413d8be916c62cec5c489c51715372e6e58a4d152a22f45c48a1d1a32023c4ad8b8b12e62cec48989c5131e063c61249bf937e28746af81b90516368254acbf509e22e2450e8b491a322e6454a8967011e2e2c6838b3b170a27146c482d106fe0bcc42e890a92cf28745c48967171628dc2a98b3b085a2e145dd8cbc952b28745c58b85152a0bca50eca1d18de290c5cc896514ae366c4da8cab1a3216f420e8b2313ee2bf43d78db10f3a252c5a886bb007e37fc5c18e53140234e46b58ac916c62bdc5f44a579732346457e87af14ae2a2445e89be98df290c6378a4f1b4a2fec5918b6897f7293c6d28bfb1abe26fc5648beb0dde36824dac083136a2c8c4fb89fd161a16f45c98a7b100623cc5108186949f2c8c4fb8a4f17e12e0e5c18c10949f2c8c4fb8a4f18822cec5b04a1d943a333c50e8ca3186631044f84ca397ea13c46518c50999f290c5cc8ccf13e62c8c5fa84f1194630544e08a0d180216f45868c87136a27f44f98615175a27bc007898d182e35745a282251bde3662643cbab190d34e659182251a7128362de841d136a283400c85531ad231dc6b582fd175a1cfc695800f1c2a2d4a4e0c9bf1abe27045fd8ac8999f27cc5918bf09867293c0058b2313ee26644cb89f10c2a0bf428f813b06fe304c6888c33199e29744e48cf5086634ba50eca1d18de367a50eca1d148535a600c8d6897d726fc3108ac8943b357c5fa84f1194630545918a1c98ef154c00c841d0b7a31da67ac13100e633d24f8cb2313e1367e6cf8bf509e2328c6288da58a3e2c8c4f984331b4a185417e8c4117d634345d48d0f1826002c09d837f18f2333c6a189c9187630745e98a31146e154c00c8a81166e35e467b81b314ba27726cfcbf509e2328c6288a4f0a3e310459d8d9e9a731c6c69c8c41175a31c4395800f135927c628f89f1174d26b64d68da319d526fe6af89bf1ab534665fa84f11946305468c8ae317f635945648cc9121130b63e088871b412e266168b88984b309463a4d079a0e358a602cc0518052fd66168bf498a331446b14cab984a32aa6d0cda11272271a4e0c9391b421bbc4e04a43985a358c5fa84f1194631424e0c621138d34666b18c2d15c6357c5fa84f1194630546288b23143b368449c8d65143a2fec5b48d1914862702564cc2d17ea13c45648ca318292b8e5718df516d529366088a4d13062e026facdf514ee37d45118d4707de247a6fac3ef1be9351e5938d46944731bc45e8b99144630b45a488bd17ea13c46b98b25155d35ce09d89f31ae6002c30382f3117a243c6168a0f123e2e247278a951a91288e6fa8a231a8137d648f8df51b952a561bf88bd13322cec4438a951c8610b468c4b6b9ac630b44f98ae316d62fd4278837f0276328c6288b230a3e269c17e8c411826002c6678c331b8a27246158c3b14e92b8e57188bd13e6353453b895b1bf225cc654898f16da2d6c4948aa10c1a061c6098b9f1a022e945a38ae714d537e66168bf509e22d246b180fb136a2e6427d8df91a0d35366168ae317ea13c46a68c0b1946256c60a8adb1aca281c714492992b62b6c4948e2894ef03ec53b800b18b22cec6e34c0b985a2fd42788c0b19463052605cd4d1aca302c6b18c2d1aca22f46a68b4917ea13c463d89291a0e247c6bd88eb05e62ad466b4c0b940e247c5938d46940f309445e8999140e221c59d8c0b1a462d626a3c37f027627cc6b9800b1a8e28cc4758c2f05e6181c7278d49118e14a45ee8d01153e289c630492992aa24a45698adf14ad335e6168d6302762fd42788a0f1a0e0b4419b8cd70da203944b38a9f0bda24ba6a6c8bd1732353448789591bea372a6a6cc2d1ac604ec5cc8b49117a2fd4278890f1a0e0b446bd8b1d066e181c4758ab519ae247c50786d11c9e259a63dcb251715247e6158dca95c7358c61689f31332265c5fa84f115c631bc63d891e95c730b46b188bd17ea13c45cc8ae3194631446a6895895c72b8c28f8b2313e604ec6b9800b18822cec6b64e299b9638a44a64a4f80162c8c4fb8a4e923f247c6168d6317ea13c46518c5092b325645698c2b1b9625bc6548275069e267457c8b0119fe24546c24d4d984a04ec1bf851f164625644f9856d1bea142c6a68c331b96273c4b78ca9131e18b45ad8cab120a345453a86151022378a571cc2d1ac62fd42788ca318a131ee63d837f0276328c6288b230a3e2e9c57184330c2a0bf46208c130016344461989c91a5d247e28f8b2313e604ec6b9800b18822cec6b64d4d8a3e27cc00586071882351c6a6837f0276333a49ccc2d127136866d08c2d985a30961a88c25123e308c50f8d5f1962325450a8e0f1512240c4e0841d136a240468d8c25176a2b246b389cd188a26ac64a8cb1142a383c7178e2c9357271c4d58159083a26d464a8d1b049e0d242498dad1986106431b8cb716ae35c451c8cc0935726ac5fa84f10f8238ca48fccb112e6325450a8e0f12b6247c4c74cb199622e344818c851732) (q (ReplayFast.packedGroup 1 0x2e6468c8a1d1c962fd44ad8d13110e25345648e2913c92e665cc8bf5943a023c68c4b99973228746af8bf509e230b47138c05159127d64df89f51332) (ReplayFast.packedGroup 0 0x26fc4fa8d5f1732368468c8a1d15ea2fd44ad8aaa9733))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2202040080049000000100020440040000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2202040080049000000100020440040000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b96 : plus l z d 96 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 96 = true ↔ _s 31 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j16.mpr trivial)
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
  exact peel_all [9,34,58,66,90,102,106,113,128,156,159,162,175,186,193,201,205] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b45,b51,b53,b56,b64,b78,b79,b81,b87,b93,b96,b100,b102]) rfl
