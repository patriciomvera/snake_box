import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 97318524526737)) (leaf 130)) (.fork (.fork (leaf 134702591025205) (leaf 4374835)) (leaf 4596271))) (.fork (.fork (.fork (leaf 452503003883) (leaf 43433863553039)) (leaf 4440531)) (.fork (.fork (leaf 44) (leaf 140203907735783)) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4440499)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 47834058006599) (leaf 4563499)) (leaf 55433817))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 51132727140421)) (leaf 4391289)) (.fork (.fork (leaf 4358441) (leaf 112705378295877)) (leaf 128108608643239))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 822053845287203942044074016780)) (leaf 473846227747)) (.fork (.fork (leaf 31339772813353) (leaf 136903762043093)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4440541)) (leaf 61026049810447)) (.fork (.fork (leaf 136905775308983) (leaf 4309321)) (leaf 57731139051561)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 112706183602245)) (leaf 54494462076)) (.fork (.fork (leaf 4276505) (leaf 86322064891931)) (leaf 4325657))) (.fork (.fork (.fork (leaf 43756789853) (leaf 70926621089889)) (leaf 58383297)) (.fork (leaf 53332287348809) (leaf 55990941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 95119232573485)) (leaf 1223161534459014884902752075886)) (.fork (.fork (leaf 35738356211743) (leaf 4440571)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 673) (leaf 56695539)) (leaf 105015105675311)) (.fork (.fork (leaf 57105189) (leaf 70927023824991)) (leaf 26941189365777)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 1247918824308831417896466317432)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 128107132035269) (leaf 48934106112023)) (leaf 4243739))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 50064736314)) (leaf 822024830477183337389646970892)) (.fork (leaf 1228113899115946189564484649072) (leaf 140200551833775))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4260121)) (leaf 106114751783085)) (.fork (.fork (leaf 4374801) (leaf 96211495673871)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 4563499) (leaf 85214097530899)) (leaf 53332555767885)) (.fork (.fork (leaf 4588017) (leaf 136904835899561)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 1143923699357457876775989264462)) (leaf 99509627953173)) (.fork (.fork (leaf 4530727) (leaf 4260167)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 4424185) (leaf 127007486189767)) (leaf 1030033819615609697566438064160)) (.fork (leaf 101716972740661) (leaf 4456897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 463107498759)) (leaf 4473315)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 46574649350)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 4555263) (leaf 132504104607917)) (leaf 139103322218701)) (.fork (.fork (leaf 134706081079523) (leaf 54843921)) (leaf 139103053717709)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 4407707)) (leaf 4309361)) (.fork (.fork (leaf 53330676293661) (leaf 4325715)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 1049828770395719859609753681960)) (leaf 51944013910)) (.fork (.fork (leaf 52212482138) (leaf 140204577906811)) (leaf 757673105447744466510940487698))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 113810124955783)) (leaf 100615985488007)) (.fork (.fork (leaf 4325683) (leaf 445120127705)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 673482904471784551806394269704)) (leaf 639)) (.fork (.fork (leaf 66527500738601) (leaf 931005867666333557036501762104)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 119311039013063)) (leaf 53778831)) (.fork (.fork (leaf 55528894341157) (leaf 53331750412305)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 62127843434573)) (leaf 55958169)) (.fork (leaf 4522463) (leaf 1030033819615609698666218192928))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 55417431)) (leaf 136905372803273)) (.fork (.fork (leaf 53017886822) (leaf 767577834835439091427274276902)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 95118829920301)) (leaf 443509318355)) (.fork (.fork (leaf 68727060930605) (leaf 4292941)) (leaf 66528440295513)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 116008879808643)) (leaf 99517413531813)) (.fork (.fork (leaf 444985893593) (leaf 35736342732825)) (leaf 4506063))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 35736342749209)) (leaf 140200686117039)) (.fork (leaf 105015642808479) (leaf 131403384971311))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 440556167885)) (leaf 56531679)) (.fork (.fork (leaf 130303739125805) (leaf 85221748859011)) (leaf 4301323))) (.fork (.fork (.fork (leaf 4374829) (leaf 1238016210762704572061983604852)) (leaf 4440557)) (.fork (.fork (leaf 4432411) (leaf 1030033818471898054197563752480)) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 945862961526514563876414799934)) (leaf 54876693)) (.fork (.fork (leaf 64328477483107) (leaf 123705863938201)) (leaf 55024167))) (.fork (.fork (.fork (leaf 4292987) (leaf 970595771292620742025836265480)) (leaf 1109271653573455062324326301760)) (.fork (leaf 48856629288) (leaf 4456873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 51129237069837)) (leaf 4243835)) (.fork (.fork (leaf 109411004637315) (leaf 4211019)) (leaf 599))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 140202699579599)) (leaf 55253571)) (.fork (.fork (leaf 4522451) (leaf 4571583)) (leaf 4424117)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 1168690358751333830316596068440)) (leaf 615)) (.fork (.fork (leaf 623) (leaf 56875785)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 881482221023039860632889884708)) (leaf 96210556149799)) (.fork (.fork (leaf 4588027) (leaf 4276581)) (leaf 53401953))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4587991)) (leaf 4424149)) (.fork (.fork (leaf 88521357598865) (leaf 4424089)) (leaf 53582199))) (.fork (.fork (.fork (leaf 4506097) (leaf 70926620958809)) (leaf 127008023060679)) (.fork (.fork (leaf 96214716899371) (leaf 4260113)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 141304358969585)) (leaf 4456887)) (.fork (.fork (leaf 70925010313297) (leaf 4366867)) (leaf 4555191))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 45099130993)) (leaf 96214716899343)) (.fork (leaf 132506789388457) (leaf 35738221977645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 4260119)) (leaf 4432411)) (.fork (.fork (leaf 4424109) (leaf 114912724066501)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 54712833)) (leaf 56171187)) (.fork (.fork (leaf 141304358969569) (leaf 633)) (leaf 460288582399)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 70926889607277)) (leaf 54303183)) (.fork (.fork (leaf 106115691372719) (leaf 4440501)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 53332690001999)) (leaf 4342043)) (.fork (leaf 18143888236565) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 55810695)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 457335431929)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 4358521) (leaf 43891023967)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 53332555767837) (leaf 657)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 475188568873)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 4440475) (leaf 4456841)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 4571561) (leaf 118209782145159)) (leaf 131407143362735)) (.fork (leaf 59928820162629) (leaf 4424081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(monoC true 17 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 732911281978507899821858521096)) (leaf 4276533)) (.fork (.fork (leaf 136905372803241) (leaf 70926084087889)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 4407683)) (leaf 121509793849421)) (.fork (.fork (leaf 4456839) (leaf 58384705)) (leaf 4227441)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 114909770817673)) (leaf 141304358772929)) (.fork (.fork (leaf 469013799703) (leaf 72018481422339)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 4456857) (leaf 119311441764563)) (leaf 629)) (.fork (.fork (leaf 110511187435657) (leaf 58384767)) (leaf 4276553))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 125906229502117)) (leaf 437603017411)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 58219437)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 127004935774343)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 641) (leaf 53332287348761)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4292961)) (leaf 123705863938193)) (.fork (.fork (leaf 57662313) (leaf 4555261)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4489645)) (leaf 111610833232003)) (.fork (leaf 1030033819615609698666218127392) (leaf 91818415939715))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342095) (leaf 84122371432583)) (leaf 665)) (.fork (.fork (leaf 55614063) (leaf 822053844696854088489839919116)) (leaf 69827243728959))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4391293)) (leaf 4538785)) (.fork (.fork (leaf 113809185431687) (leaf 99517815234611)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 123709890863261)) (leaf 4325759)) (.fork (.fork (leaf 58203051) (leaf 53332287234073)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 131403384938543)) (leaf 114912858317001)) (.fork (leaf 4473335) (leaf 4407751))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 827006209981051255601953849358)) (leaf 114912858284177)) (.fork (.fork (leaf 4243837) (leaf 4571571)) (leaf 4309293))) (.fork (.fork (.fork (leaf 51809779796) (leaf 762606125262424593148619816980)) (leaf 46843117578)) (.fork (.fork (leaf 120406926319643) (leaf 4227381)) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 53689057392)) (leaf 58384717)) (.fork (.fork (leaf 4243795) (leaf 99509896421429)) (leaf 172))) (.fork (.fork (.fork (leaf 49796268086) (leaf 123705863954585)) (leaf 1049843277800734667185996464168)) (.fork (leaf 935920755438411884356153589818) (leaf 64328208916533))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4276531)) (leaf 841863304062539150880236142612)) (.fork (.fork (leaf 4325685) (leaf 107212249784323)) (leaf 4571537))) (.fork (.fork (.fork (leaf 601) (leaf 42951385169)) (leaf 124808194449539)) (.fork (.fork (leaf 140204578660475) (leaf 464584073995)) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 38521659407)) (leaf 24740152582149)) (.fork (.fork (leaf 42334217707533) (leaf 4407755)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 88521223397525)) (leaf 130304007577645)) (.fork (.fork (leaf 58384693) (leaf 47832447000599)) (leaf 42414448713))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 141304224751857)) (leaf 139105067245805)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 128107668906181)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 53598585) (leaf 53385567)) (leaf 69827243532351)) (.fork (.fork (leaf 4235779) (leaf 87421711769627)) (leaf 4506087)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 131404458745903)) (leaf 4407703)) (.fork (.fork (leaf 457201197817) (leaf 812149115899509319876720754696)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 136904835670185)) (leaf 105015105904687)) (.fork (leaf 70927023611969) (leaf 871577492225609515379708264480))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 121510599237781)) (leaf 105015105871919)) (.fork (.fork (leaf 4588021) (leaf 4292989)) (leaf 671))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4292929)) (leaf 128106595147973)) (.fork (.fork (leaf 131403384741935) (leaf 135805726941411)) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 226)) (leaf 5014110)) (.fork (.fork (leaf 461496689413) (leaf 134705544192197)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 4587983) (leaf 85222151577731)) (leaf 141304224555201)) (.fork (leaf 141303956250817) (leaf 54483429))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 54628696190)) (leaf 4243763)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4342041)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 4260137) (leaf 55974555)) (leaf 99509896388659)) (.fork (.fork (leaf 57613155) (leaf 106115288703129)) (leaf 4391243)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 136905775440055)) (leaf 4587977)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 643)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 58384741) (leaf 53286355050)) (leaf 4596271)) (.fork (leaf 83022322917507) (leaf 55530236715013))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 792339658304644129070137147424)) (leaf 101716973494325)) (.fork (.fork (leaf 70926889525313) (leaf 123709085556937)) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 4489729)) (leaf 52822711)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 137997098901595)) (leaf 53002939)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 59930430972003)) (leaf 122606352326811)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 1049843277800703140339202981928)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 4325659) (leaf 26)) (leaf 87421443301511)) (.fork (.fork (leaf 95117218521101) (leaf 4555257)) (leaf 80823165411331))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4456911)) (leaf 635)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 53331750395921)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 931005867666333557035696324664)) (leaf 114912455172233)) (.fork (.fork (leaf 4473319) (leaf 7129)) (leaf 69827109511255)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 119307817394313)) (leaf 4506061)) (.fork (.fork (leaf 136905641205941) (leaf 58039191)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 4538779) (leaf 4489633)) (leaf 53332287299617)) (.fork (leaf 53959077) (leaf 39192829977))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 69825364353055)) (leaf 101716973658265)) (.fork (.fork (leaf 135805190037703) (leaf 92919001325703)) (leaf 846815668756404478836625424406))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 96211495690287)) (leaf 53331750412361)) (.fork (.fork (leaf 4325729) (leaf 4571567)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 134702322327605)) (leaf 4301323)) (.fork (.fork (leaf 44535388905489) (leaf 4260209)) (leaf 1242968575382764907674482425974))) (.fork (.fork (.fork (leaf 4374809) (leaf 57072417)) (leaf 985462536780692576485103419406)) (.fork (leaf 931005867408065628105368862776) (leaf 135804653068439))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4538829)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 4292909) (leaf 827006209981051255601953849414)) (leaf 58384669))) (.fork (.fork (.fork (leaf 4325757) (leaf 99517816152117)) (leaf 45631544647683)) (.fork (.fork (leaf 4456905) (leaf 4243805)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 118210990497927)) (leaf 48934106603603)) (.fork (.fork (leaf 127008828317795) (leaf 53332555702301)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 4571585) (leaf 1138976170440675999679115264076)) (leaf 55056939)) (.fork (leaf 123709085196433) (leaf 70925010083873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 31, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 62129856700463)) (leaf 4358501)) (.fork (.fork (leaf 4407791) (leaf 87421577420827)) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 4276485) (leaf 4555249)) (leaf 53332690001951)) (.fork (.fork (leaf 117111747322053) (leaf 4374849)) (leaf 5021748)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 17044242358287)) (leaf 4571527)) (.fork (.fork (leaf 92918464454791) (leaf 46734412161093)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 4407727) (leaf 451026428647)) (leaf 4358525)) (.fork (.fork (leaf 70927023825015) (leaf 4407779)) (leaf 4243789))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 56335047)) (leaf 4538821)) (.fork (.fork (leaf 67626206978075) (leaf 673482905652448238364382052364)) (leaf 4456945))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4374811)) (leaf 4407783)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 54499815)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 136905775325399)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 4571529) (leaf 69823216607263)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 4571523) (leaf 443375084243)) (leaf 70927023743073)) (.fork (leaf 136901614297269) (leaf 442032743119))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 51272843340)) (leaf 70926889525345)) (.fork (.fork (leaf 4440533) (leaf 42334217674757)) (leaf 4456865))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 132506252353741)) (leaf 45501833335)) (.fork (.fork (leaf 4407767) (leaf 437468783299)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 50467438656)) (leaf 53331750395977)) (.fork (.fork (leaf 141302345474209) (leaf 5021876)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4374837)) (leaf 461765157637)) (.fork (leaf 4538777) (leaf 127005875364007))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 43354087511)) (leaf 132507057627309)) (.fork (.fork (leaf 136905775554777) (leaf 4571575)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 441898509007)) (leaf 136904835801289)) (.fork (.fork (leaf 99509359501333) (leaf 53975463)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4465183)) (leaf 46732801122309)) (.fork (.fork (leaf 99515801968661) (leaf 4440525)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 1084509830141125496230477217846)) (leaf 56892171)) (.fork (leaf 56908557) (leaf 139105066262651))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 4260217)) (leaf 4342047)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 58384671)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4424137)) (leaf 57088803)) (.fork (.fork (leaf 53330676293663) (leaf 141304224768237)) (leaf 66526963769417)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 132506252353681)) (leaf 4538839)) (.fork (.fork (leaf 62125695672361) (leaf 97318389293101)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 688339999733990172990103502854)) (leaf 110512261111943)) (.fork (leaf 121509793800269) (leaf 56498907))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 141304358985967)) (leaf 4342093)) (.fork (.fork (leaf 120407060602907) (leaf 53332287348821)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 48934106603545)) (leaf 123705863954577)) (.fork (.fork (leaf 128106594902153) (leaf 70926889590881)) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 34638307647519)) (leaf 4407731)) (.fork (.fork (leaf 99509896388629) (leaf 693292363247137775041065943048)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4522453)) (leaf 53332689952847)) (.fork (leaf 99517816021045) (leaf 44535388872717))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 53328528777233)) (leaf 123710025212113)) (.fork (.fork (leaf 53332690051161) (leaf 141304224686305)) (leaf 135805190037671))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 42280214599)) (leaf 4555181)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 51129505521691)) (leaf 693292364427729395758477246472)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 53328528793617)) (leaf 127008023044231)) (.fork (.fork (leaf 96214716899367) (leaf 62125695688749)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4522495)) (leaf 62128917192777)) (.fork (leaf 58399683) (leaf 136904835899593))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 123708011454621)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 577)) (leaf 4325655))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 708149458509379421723259224078)) (leaf 4276521)) (.fork (.fork (leaf 29138736029701) (leaf 109410601984131)) (leaf 48932092846103)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 1005271996146404661023355322390)) (leaf 4227413)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 18144022454287)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 4506083) (leaf 67626072694811)) (leaf 95115071070253)) (.fork (leaf 4424105) (leaf 1228113899115955198964373520496))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 1267728283084220669928156954752)) (leaf 4555177)) (.fork (.fork (leaf 40132468775) (leaf 119311307448473)) (leaf 4555235))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 1084492905179650891422031331382)) (leaf 70926889607285)) (.fork (.fork (leaf 4276565) (leaf 120406926254107)) (leaf 130307497681093)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 51132995575837)) (leaf 55401045)) (.fork (.fork (leaf 453979579121) (leaf 34636696870927)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 435992208065) (leaf 140203773255855)) (leaf 58384685)) (.fork (.fork (leaf 123709085556881) (leaf 56924943)) (leaf 100615582834823))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 57252663)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 53565813) (leaf 4292891)) (leaf 53332690051153))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 92919001391241)) (leaf 4587989)) (.fork (.fork (leaf 58022805) (leaf 132507057823917)) (leaf 4211015)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4342021)) (leaf 136905372803303)) (.fork (.fork (leaf 132506789404841) (leaf 68726792429613)) (leaf 891386950410734484999266435112))) (.fork (.fork (.fork (leaf 4407775) (leaf 57730333745221)) (leaf 4399639)) (.fork (leaf 140204578824383) (leaf 106115288703145))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4243757)) (leaf 37934560485379)) (.fork (.fork (leaf 44535523156041) (leaf 4358445)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 29139004497941)) (leaf 70926620958785)) (.fork (.fork (leaf 4374789) (leaf 4473285)) (leaf 4456919)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 58384719)) (leaf 139100905971885)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 125908377215173)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 54352341) (leaf 4588003)) (leaf 469282267927)) (.fork (leaf 4506031) (leaf 133))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 66527500509225)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 70927023808609)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 54696447) (leaf 132506789388489)) (leaf 4456961)) (.fork (.fork (leaf 88521223381137) (leaf 458677773053)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 62127843434569)) (leaf 4497955)) (.fork (.fork (leaf 34636696870935) (leaf 4555239)) (leaf 4538755))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 66528037642341)) (leaf 99513654485013)) (.fork (leaf 4522457) (leaf 4243813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4342033)) (leaf 4506001)) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 4227369)) (leaf 4227333))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 68725987057749)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 99516339658901) (leaf 132506252353737)) (leaf 4473223)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 141300197744801)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 4358513) (leaf 1247920940039705221737177874552)) (leaf 4391281))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 58384753)) (leaf 131407277777123)) (.fork (.fork (leaf 128108608643271) (leaf 841863304062557166928214392852)) (leaf 136903762043081))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 54319569)) (leaf 455456154355)) (.fork (.fork (leaf 107211712913411) (leaf 4538831)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 4424193) (leaf 140200686117023)) (leaf 35737953542169)) (.fork (.fork (leaf 53823291506) (leaf 127005338427527)) (leaf 4424141)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 62129722662957)) (leaf 29140078370853)) (.fork (.fork (leaf 4587981) (leaf 140204310323383)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 140204444672215)) (leaf 101717107974313)) (.fork (leaf 112711552868493) (leaf 134702322573365))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 24740957921293)) (leaf 458812007165)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 1178586625400023222798062420060)) (leaf 4440493))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4555259)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 56187573) (leaf 1228113899115955198962762645616)) (leaf 62128917192783)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 452637237995)) (leaf 58186665)) (.fork (.fork (leaf 4489679) (leaf 130306155323589)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 911196409186092210183895384112)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 132505178595533) (leaf 66526963769431))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 29140078338053)) (leaf 4309265)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 30239724216359)) (leaf 141303956300009))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1030033819615609698665949691936)) (leaf 120407194820635)) (.fork (.fork (leaf 4374813) (leaf 473711993635)) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 693292364427837482149534138376)) (leaf 132505178546321)) (.fork (.fork (leaf 48051224604) (leaf 57629541)) (leaf 4276563))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 438945358537)) (leaf 42336097181701)) (.fork (leaf 46734143692805) (leaf 58384765))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 1129071441200555326253214793800)) (leaf 4555201)) (.fork (.fork (leaf 112706183635021) (leaf 1218209169838954549289179250796)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 1138976170883411369896697168012)) (leaf 134702322458677)) (.fork (.fork (leaf 70926889607261) (leaf 47380054034)) (leaf 69825498701855)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4505987)) (leaf 139103053652125)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 64328745918563)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 57285435) (leaf 55531042054213)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 55531042086981)) (leaf 66528306044981))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 120406925860891)) (leaf 69827243729007)) (.fork (.fork (leaf 132503030849709) (leaf 461630923525)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 141303956250849)) (leaf 62129454227497)) (.fork (.fork (leaf 4211071) (leaf 4407695)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 26941189365801)) (leaf 645)) (.fork (.fork (leaf 647) (leaf 46173003905)) (leaf 53332555735073))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 35738356146207)) (leaf 135804116164759)) (.fork (leaf 458543538941) (leaf 112711552966797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 75] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 1119166712108022117865006071876)) (leaf 1163737994057491022556762914902)) (.fork (.fork (leaf 96210421899303) (leaf 454113813233)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 4522401) (leaf 4309289)) (leaf 4260193)) (.fork (.fork (leaf 35737416622125) (leaf 110512261243017)) (leaf 4342113)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 124808731320451)) (leaf 4407759)) (.fork (.fork (leaf 70927023349823) (leaf 69825364418639)) (leaf 5218911))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 40266702889)) (leaf 4473241)) (.fork (leaf 4260169) (leaf 62128917192721))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 4473271)) (leaf 69826572574767)) (.fork (.fork (leaf 4276601) (leaf 44535522664463)) (leaf 54680061))) (.fork (.fork (.fork (leaf 58384681) (leaf 95118293082253)) (leaf 4325661)) (.fork (.fork (leaf 4522497) (leaf 33538661785629)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4571565)) (leaf 464718308107)) (.fork (.fork (leaf 464852542219) (leaf 53762445)) (leaf 4489627))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 55630449)) (leaf 4571547)) (.fork (leaf 88521223397517) (leaf 451160662759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 132506252353743)) (leaf 138003407855771)) (.fork (.fork (leaf 136901614280873) (leaf 141303956299993)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 4342045)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 53008689) (leaf 130304812884013)) (leaf 88521357615255)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 54893079)) (leaf 35737416605737)) (.fork (.fork (leaf 141304224751841) (leaf 4342101)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 56367819) (leaf 4358523)) (leaf 4210999)) (.fork (leaf 437334549187) (leaf 4571545))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 476665144109)) (leaf 68727329169461)) (.fork (.fork (leaf 130307497500845) (leaf 105015105904783)) (leaf 4227357))) (.fork (.fork (.fork (leaf 4243787) (leaf 478275953455)) (leaf 4530727)) (.fork (.fork (leaf 31339638497305) (leaf 1262776220732490710621275799678)) (leaf 4555265)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 679)) (leaf 57645927)) (.fork (.fork (leaf 575) (leaf 135804250415303)) (leaf 4522419))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 1257824460501553204927940493436)) (leaf 53942691)) (.fork (leaf 473577759523) (leaf 4587979))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 53188935)) (leaf 35738356211759)) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 469148033815)) (leaf 118211393167559))) (.fork (.fork (.fork (leaf 455724622579) (leaf 135805324288227)) (leaf 58006419)) (.fork (.fork (leaf 443643552467) (leaf 119311441666201)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 4407687)) (leaf 4227353)) (.fork (.fork (leaf 141304358985951) (leaf 141304358904033)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 4571543) (leaf 66526963769429)) (leaf 931005867666333555936184696888)) (.fork (leaf 100617059360903) (leaf 4227433))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 139104933028021)) (leaf 72019286728707)) (.fork (.fork (leaf 4276503) (leaf 861672762837914890463374573596)) (leaf 4268551))) (.fork (.fork (.fork (leaf 55450203) (leaf 78624276406403)) (leaf 4260161)) (.fork (.fork (leaf 464449839883) (leaf 138003542139035)) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 688339999733990169691568619526) (leaf 4456935)) (leaf 98)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4465183)) (leaf 4325717))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 97318390276241)) (leaf 250)) (.fork (leaf 4497955) (leaf 4391245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 136904298930389)) (leaf 140204713140347)) (.fork (.fork (leaf 138003407790235) (leaf 4243741)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 66524816023605)) (leaf 98416693764227)) (.fork (.fork (leaf 95115071037453) (leaf 29139004465157)) (leaf 452771472107)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 99513654517813)) (leaf 4522421)) (.fork (.fork (leaf 4571573) (leaf 4522395)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 47830836387863)) (leaf 4522491)) (.fork (.fork (leaf 130303739076653) (leaf 4489665)) (leaf 110512261177481))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 26941055115281)) (leaf 61026049810471)) (.fork (.fork (leaf 4424177) (leaf 53332287299657)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 53332555735117)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 4489725) (leaf 56515293)) (leaf 1005262323854377006304043515926)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 48933972287513)) (leaf 457066963705)) (.fork (.fork (leaf 4522423) (leaf 106115557138605)) (leaf 55827081))) (.fork (.fork (.fork (leaf 53926305) (leaf 56154801)) (leaf 140204578889919)) (.fork (leaf 85214097530891) (leaf 44025258081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4227453)) (leaf 48934106505241)) (.fork (.fork (leaf 4424097) (leaf 4342039)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 127008962797667)) (leaf 57730333810761)) (.fork (.fork (leaf 66526426865689) (leaf 118207768879239)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4243797)) (leaf 96217938911367)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 117110136348821)) (leaf 56351433))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 134702859460661)) (leaf 123709622509769)) (.fork (leaf 76425118900227) (leaf 114912858316945))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 132506789404873)) (leaf 80823433846787)) (.fork (.fork (leaf 54663675) (leaf 136904835915945)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 101717107974297)) (leaf 136904298930377)) (.fork (.fork (leaf 132503030833297) (leaf 871577492225609516479219892256)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4571553)) (leaf 132507192058031)) (.fork (.fork (leaf 140203907735727) (leaf 66524279119897)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 122) (leaf 127008828350631)) (leaf 52231030431771)) (.fork (leaf 4210975) (leaf 1193447346517305449837751713954))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4505999)) (leaf 593)) (.fork (.fork (leaf 57729796874309) (leaf 4325753)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 123709622395033)) (leaf 35736342749201)) (.fork (.fork (leaf 53332689936415) (leaf 836910939368709853920291733522)) (leaf 18143888220177)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 47782756376)) (leaf 66526426767385)) (.fork (.fork (leaf 105014032031895) (leaf 58384737)) (leaf 57269049))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 139105067032699)) (leaf 454248047345)) (.fork (.fork (leaf 631) (leaf 4473257)) (leaf 18143888236557))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 62127843418185)) (leaf 35737953558581)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 127005338443943)) (leaf 4358451))) (.fork (.fork (.fork (leaf 4292893) (leaf 53331750363153)) (leaf 439079592649)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 11545744547843)) (leaf 106113677893785)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 460154348287)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 106113677861009) (leaf 4268551)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 57990033)) (leaf 653)) (.fork (leaf 4211023) (leaf 134702322065461))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 41743278143)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 118208171532423) (leaf 53328528744465)) (leaf 4473301))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 1158785629216065251710269030484)) (leaf 136905775440087)) (.fork (.fork (leaf 45636067449) (leaf 141303419248833)) (leaf 66528440164439)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 69825498701903)) (leaf 141304358985975)) (.fork (.fork (leaf 100617059377319) (leaf 88521357615247)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 4243717)) (leaf 445254361817)) (.fork (leaf 62127843385361) (leaf 70926889590897))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 66528440148023)) (leaf 54532587)) (.fork (.fork (leaf 134704738771141) (leaf 123708011454617)) (leaf 4407803))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 39058595863)) (leaf 4407743)) (.fork (.fork (leaf 4342091) (leaf 585)) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 66527500738633)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 137997233119323) (leaf 4588033)) (leaf 58384727))) (.fork (.fork (.fork (leaf 4391269) (leaf 4489713)) (leaf 4456953)) (.fork (leaf 55073325) (leaf 1138976170883411369896294056012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 817101480593356630685620125706)) (leaf 55530505150469)) (.fork (.fork (leaf 57056031) (leaf 14844950634499)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 123708011454623)) (leaf 40669405231)) (.fork (.fork (leaf 50601672770) (leaf 125909316690019)) (leaf 65424633258007)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 1134023806189564056888371396682)) (leaf 35736342732817)) (.fork (.fork (leaf 53205321) (leaf 55040553)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 4473337)) (leaf 121510330736837)) (.fork (.fork (leaf 4424133) (leaf 4456849)) (leaf 1228113899115955196763739390064))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 5014111)) (leaf 131407143526567)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 140200686117047)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 4522393)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 127007083520135) (leaf 732911281978543932467369508872)) (leaf 4424073)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 70926084087873)) (leaf 4505993)) (.fork (.fork (leaf 53795217) (leaf 443777786579)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 4440523) (leaf 1143928535577249675704961974350)) (leaf 85214231765019)) (.fork (leaf 655) (leaf 4260175))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4440469)) (leaf 85214231748619)) (.fork (.fork (leaf 4587973) (leaf 625)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 4538837) (leaf 137997233135739)) (leaf 69823350956063)) (.fork (.fork (leaf 128107132035271) (leaf 66528305913909)) (leaf 96217938927759)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 128108474425541)) (leaf 135805189939383)) (.fork (.fork (leaf 113811198697607) (leaf 121510330736797)) (leaf 54335955))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 109411541508227)) (leaf 673482905652376172523805573128)) (.fork (leaf 53331750035473) (leaf 478410187567))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 1183547452611514839356069363806)) (leaf 86322065793051)) (.fork (.fork (leaf 58384665) (leaf 649)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 4489723) (leaf 926053502751125314043747418166)) (leaf 4292939)) (.fork (.fork (leaf 136904298930329) (leaf 926053502972490749277473914966)) (leaf 114909770817679)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 96210421899279)) (leaf 114909770817677)) (.fork (.fork (leaf 141300197695649) (leaf 69827109511223)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 66524279136309)) (leaf 30238650343447)) (.fork (leaf 4424129) (leaf 4522489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 58384657)) (leaf 51132727140365)) (.fork (.fork (leaf 44964896879) (leaf 103915728511021)) (leaf 56138415))) (.fork (.fork (.fork (leaf 4227425) (leaf 4489709)) (leaf 4309253)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 1158785629363652716749034913876)) (leaf 141304358969537)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4211027)) (leaf 68726792233005)) (.fork (.fork (leaf 4210971) (leaf 68727732084829)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 124807791796355)) (leaf 53330676293649)) (.fork (leaf 68727597867061) (leaf 4227345))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 96210421866511)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 56548065) (leaf 140204578889967)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 4227393) (leaf 70927023743041)) (leaf 106114751766673)) (.fork (.fork (leaf 439213826761) (leaf 85218258296859)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 96216999387271)) (leaf 68725718556749)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 118211393151111)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 450892194535) (leaf 69827243663455)) (leaf 134705544077493)) (.fork (leaf 583) (leaf 121506840682651))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4334095)) (leaf 141302345244833)) (.fork (.fork (leaf 42682916941) (leaf 62126769446957)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4260151)) (leaf 4440573)) (.fork (.fork (leaf 44535523123217) (leaf 1129071441495734758279226654792)) (leaf 127008023109831)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 911196409186092210184164016176)) (leaf 62129453998121)) (.fork (.fork (leaf 4391295) (leaf 4473303)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 1163730740281207899548793618518)) (leaf 4407799)) (.fork (leaf 96218744217647) (leaf 88520954929289))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 472235418401)) (leaf 4210967)) (.fork (.fork (leaf 51407077454) (leaf 141303956119769)) (leaf 4522389))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4506059)) (leaf 114912724066449)) (.fork (.fork (leaf 4325697) (leaf 4292895)) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 455858856691)) (leaf 95111849811981)) (.fork (.fork (leaf 58384725) (leaf 4506057)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 4538769) (leaf 1267728283084220674327277469824)) (leaf 4325755)) (.fork (leaf 58384761) (leaf 470624609051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36466a480db1a8d363e6a48af91a8d36366a4875d1a8d362e6a4836d1a8d36266a485651a8d361e6a48b391a8d36166a482d10601360e6a4887306012fae5f58d489b0335241768d469aff13b46a44d7d81d235226bdcb071a9135e63b48d489aef0df46a44d75924635226b9c7a3042135c63a485d10c3e213415289c702f2259450184c700f935be47f830e9adb0fec2d54d3f9a7e18bc1a94d69919e35246088c0d1a9535ae4f287670bda358432884db1ad634fc6788d5b072213ac1a983ed0c5e147416c814d1ad135ae1a1844106a535a62d182309ac326d46788d609acf0b2c4368cdf19c626fa6b2c2990461358651d82309ab734ec5aa8c37186a0ae40d687af1a81358e6aa8bcb17922f0c6b18bc91786356c1798c8b191e35843774d639616323464982f30dde1f340674d619a8a1f341478d5f95d635763248b2c9ab735541ea80cf10e21f3432486ef165a32541478d449a9b1a5c32884db08820d4a6a2cb9b173a28442bc808b0a292f1e6ab8d55178e176c575864912da033c6a28b2d051e022c6a68579177a323c1794d4d8ea2176c5758649019e25b46a64bc79aaa355c4b685db019e2f045e38d5985e6322c3774d578ea235561218d53973e2e746a9831b107625141cd828f1616022c62f85789aa714545cd8a1118b2316c2bc8b0b0e2a0e6c41d4d518686110426d4d4f8dde2ef41794d4d8dde351464a8b2d0af20a3c0454d4b8522019a6a3caad1a8d35263868d47909e12926a2cd45177a2f141798c8d161535163778c8b19260bcc5df8b0a9a87130461988649a83130468d88649a7f2b5469eca591a772d541de4d39878617ea69bc5c70bf534d60d785fa9a67297c2fd4d318d7a17ea697c2bb0bf534b642e85fa9a5712dc2fd4d29888a17ea693c03f0bf5349658e85fa9a471ddc2fd4d2184e617ea68fc5fb060a079a68ec5fb132e079a68dc5fb080e079a68cc6610df1345e12d86f89a2b11b437c4d1380ba1be2688cb430df1343e4f388a49a1b18f44524d0b846a2292684c44f1149341e02088a49a0b2c944524d038f022292680c393114933fe49d88a499fb164c4524cfb954a229267cc703114933de18888a499eb22bc4524cf38fce2292678c8a505ea13ea677c8a5161e13ea676c8a5124e13ea675c5fb040e03d2674c5fb083603d2673c5fb003603d2672c5fb16f603d2671c8a511561002670c8a50a0a100266fc8a501fa100266ec8a5133e100266dcac70df133661b386f899af244437c4cd58abe1be2669c14f0df133464fd86f8999f194c37c4ccd84961be2665c8010df1332623086f8998f014437c4cc588861be2661c6f9007a0c02660c6f916360c0265fc6f9070e0c0265ec6f912620c0265dc6f90b0a0c0265cc6f902da0c0265bc6f9143e0c0265ac6f904e20c02659c6f910420c02658c18901e932be14b80f4995b125407a4cab812203d2654cab701e9329e38d80f4994b007407a4ca38fbe03d2650c3eb01e9327e4c280f4993b13a407a4c9b81ea2c0c4ca4c9981ea0de44ca4c9781ea15cc4ca4c9581ea28344ca4c9381ea198c4ca4c9181ea09744ca4c8f81ea11bc4ca4c8d81ea017c4ca4c8b81ea2d144ca4c8981ea22c42004c8781ea141c2004c8581ea03fc2004c8381ea26942004c818f961be263fc3d30df131f64b586f898f710042ec80f498f310040e280f498ef100453880f498eb100436780f498e7041c2004c71935e1002637c60d080131b6104840098d72df42004c698fb21002633c3e5080131964bd840098c71004502800098c31004129800098bf1004233800098bb100402c800098b710043ca800098b310041d3800098af15140f34c558262079a629c9df03cd314631c81e6989f112c0f34c4d9642079a625c77b03cd31261c681e6988f01e40f34c45953e079a621c30b03cd310645481e6987f140c0f34c3d83ce2e442fd4c3b83ce1fb42fd4c3987f2079a61bc1e705ee17ea61ac1e7162a17ea619c1e7125e17ea618c49f060130be04e8300985b2b0c1804c2b8e4e0c02614c3310601309e4698300984b075c27d4c23951613ea610c6ed09f5307e17884fa983b225427d4c1b89f6199c4524c1983ce05444ca4c1783ce27f44ca4c1583ce19544ca4c1383ce09344ca4c1196d60c02607c1910601303651f830098171a741804c09853a0c02603c8470601301624d830098072af41804c018e420c025ffc32b06012ff6465830097f70c0403b86f897f30c0454e86f897ef1bf41804bf586020c1c37c4bf3860213fc37c4bf1860217f437c4bef860207b437c4bed860203bc37c4beb89a60c025f4c5e713292f9e541899497cb1b944ca4be385c626525f0c88d13292f7e070899497bb2bf44ca4bdb901226525eccb3d13292f5e3cb899497ab0ea44ca4bd3932a212c07a4bd1932a026c07a4bcf932a2b0407a4bcd8e4a26525e5c995022e03d25e4c9950c3603d25e3c995085e03d25e2c995004a03d25e1c99516be03d25e0c995078e03d25dfc99512c203d25dec9950b9e03d25ddc9950aea00025dcc99502ba00025dbc995141e00025dac301072a1be25d9c17d06012ec65168300975f1a0c1804bad850a0c025d5c83306012ea62428300974f108c0004ba5803e00025d1cb5700012e86000863108012e7e000847b08012e76000807508012e6e0008a990801) (q (ReplayFast.packedGroup 6 0x25944e38a4b1dce05e431b830d09c603447a14e8b9d1612aa7a6c34f00b53d2e31b83fb01a13d2629d88651e8f256c2594f458b820ae41a1844106a53cb672886970a3a0fb43b384eb0bda0e444da8f2d10853d0e2ac8cc3028d3b2e3038eca9d93077c7644d3f9a7e1b626abc2b11aad3bfe77f82ea9da33b442d14f4186a623e4220887e9cb33a3c17e4f279e4e275a76fcaf316e60d4a74bc2390d023a5c76f88310c9218fc1878e811cb2397a797cf2f167d3cfe1878f3d8c7e20c2748ce011a32383c4ed8e91068e3cee1fd86369e73253c79bc55b0005313671e87c5189a087279ac9e100b53cce2208f0c9e6311ac0854f2f89ca3b0454a4f2d9a3a13041a989e50d721ffc29d8b7315e53bee2388efa9e5725942634f298b5a235a793c86512b6216a792c0e31e4705842014f219c62322274bce971aad3c7e28786ab047d3c761fd87629a8314ec25986b912b6350278dce2b101d3c661fd8abe9ca339441a94f1790fe23e278ac33b0f993c4e0bc807d0b5a0b1429487c09daf3b5c1a94e998b5a14a2775c7c11dd53a8e6ab8ea31aa63a6444b4f1185c22bfa787c7ff10853c3626d86509d2b3a545474f0b9c02276a74cce891d320fc2744cdd51d113c2673587f09e0f10a41964f058676058c03486ae9e07058c0348a509e032c145a34eff97060c840c58ed19da234fc16c4ee78186259477389c69dfb38fc3614efb8d4e3be609d85291def1f044344ef589a20f5419d8edd9dba1aba779c7c108e23bc635385289ddf0134776cebd0ec53bae162807c9a7b110469e80bc9dd32a044864ee78d4e292c29481790f823b8c162830d00f93b962f2879a9dc72c7c6a487789dc3226c4944edf95d6176c2988a511dbb01a44d08163116617d42784edb89e2058c0344ed98852063276bcd1d098235464f28d3b1aa2194274bce97056132266448ce319d207ba76aca8f1da7214c076866b16993b460a689e49d9f063421483ee9d9b390c28d4ecb8de23b2658882670f4a12a46ab4ec79c9614c44298b4d0cd603b45478101106208e431f8681116617d4278816300d21abc19d87cd15d619245cf8b0b165a0a3c740830e9d8b05e403e8a4b098e3b0e4e389649d8317940f44ebf91da0dd275bcccb18fe33ac6728eb69d7b0fec4fb4ebb8ab6052275cc04d19860772741cc7f1d053ade3b9864b1ce6077275acdd503c53ace1548eb1934207e4459898c9d5f2e6c5088515178e14c44298b4d0cd603b4547810113413ab661d847c9d5726cc5f8831e99df375c67783ef0fc20dc457d89190c66371c63a8c7919893aa62fc8c6905f93a9e5d48e13076e2f760ce8bdd054d3a9672c8b0a9d472bac2ed85311d43214c4d08b4d020219ac54780ec9d3f36dc70c83630cd236b444b4e9d98b215e274dc64910e20bca74cc2b11d2f2d3433580ed151e3a5608089a09d27237c14686b718fe375c1e487731cfe078a732ce65172d3a46719830d1406373c0b94e7f880639fc0ee4e8f9cfa27da746ca8110e93a2e21483fc9d1337e44c84e879b6e0c7446784749d0b1adc4c84e838ee60772740cc5d18c2351273fca8103fd39f61fd8b969cf723b45764e798fd239de21484aa9ceb2a042054e7395da23b45c74e718bca1812737c773121539b61ba8e6b91da08b2734c22d11da17da733c7631ccb0fec0094e63972e39861fd8b869cbf318c5cf8b0a9abf2ef45df86ef16161f346af4e5d95d6192272dcd550bb614c40ec4e59965a0a3a6abc1d9139a071c6ab4e5789820d4c69d8e5586861102729ce4d10c9394615c83430882136c32889e49c9f14ec35c84c09c9b2d543d74d3b9a7606b269ecd3d0169392e4b68d569aab033c6aa4d5393e6354a724c0ab1595391e39683369c8b236c2964e4382422722720c625043d38fe21c80309c7b2da43e34e3b879e25a271cc5d7038138de53786cc9c6b0b2c4364e338996032a718cae50e9538be1ac89049c5b154409f4e2b88aa011a714cb290f09389e1cb893c9c4b16640bf4e23945e1a12710c289106d387e24480849c3b04144d54e1b8c12080a70cc417002d385e5bb87d49c2b0f7c4bb4e1394fa1b7a708c2db1109351e2ef8d469c1f07246a34e0d8daa351a705c2d51a8d382643d8d469c0f1e8c13e4e058f4620aa701c7a3090138066a384a30df137fe6a380a70df1336e66d8d469bfb18846a34dfb8436351a6fcc4351a8d37de0168d469beb2d946a34df38f86351a6f8c3cd1a8d37be4b38d469bdb174c6a34deb837a351a6f4c3151a8d35266a388b51a91379e6a3850b1a9137966a389a71a91378e6a382011a9137866a384151a91377e6a380151a9137766a387d31a91376e6a383dd1a9137666a389751a91375e6a388590df137566a384b10df1374e3d1807e9ba32a9c6a34dcf8e0a351a6e6c3131a8d372e3d189f09b931e8c3234dc78f4615a42004dc58ff235226e1c45b1a9137060248d489b7f2cbc6a44dbd8f1635226ddc39f1a9136e66a48033060130466088d489b6f35243e483009b6b2b9c6a44db38e9a35226d8c35b1a9136be4838d489b5b154c6a44dab828235226d4c9ef1a91369e3228d489b4b09046a44da388ae35226d0cd470fae35226cfcd4707c235226cec9791a91366e6a485e31a8d36666a486e11a8d365e6a482dd1a8d36566a488871a8d364e6a384e11a91) (ReplayFast.packedGroup 6 0x357441880450e92174430f80a50f3a3244806839106f6279469d83431e6617b45828b47109a271c4b280c307960a945448f790a7633c46b287ff1a4219dc1b884490ea6338466e901b1aba20c402287490ba2187c052879d192240341c8837b13ca34ec1a18f330bda2c145a3884d138e0f2c1528a891ef21cd429d84b319e235943ff8d210cee0dc422487531bfe338466e9011105a3d0c6408e2f048a2fec65a8cbb197e3cc435c84c11866244c7b588652032300c4ad80bd13263fd280dd01b10ca30cc80a84c1105a3d0c35c8c811c5e09145fd8f309cdf338466e8e6ea037393480b86b9098230a47a04f318b8239344c9886506a6110443f8f30a033338c66e81791ba238342c54f3191f2300c79850178966338c66e8e4d12b61ae43f984c11b723ab46d08dc302f237442c550159ef214ec4f28cf11aca1ffc6458c63186613041a989a10d7211042e0887f152e23e435981d91d8e1bbc3858e19005d404e45e8a55005d40466ae8831008a1d242e8861f014a1e74648900d07220dec4f28d3b06863ccc2f68b05168e21344e3896501860a945448f790a76348433b83710892322c6718cdd18c61d644a38561098205e435c8ee30b82393471b8a9710ca26840ec8ec70dde1c2c70c8b66a01f338466e882d19023454122500d991630d42608d5d106201143a485d10c3e02943ce8c37134221948068e4d15121ae429d8f78a01b3244646892106f62d1c1c8884d179207644e386ef12ca030c763500b9c5a189a804ce3319c633740aa8e0d126d353628e8d4d13c9401e38383f6a00b30dc61a8e50a0072e7c5ce879f068a0a7c5e64d4f9c3e28c26aacd5505e5392e63b8c790d313fbe60d8d831b2a3fba751cdb702462ffc1324e9798ba0c3c31f88311c2e076474b8ea3146a0fc27decfbd03b214c42ed8e4b15d61bbc6a98bbd112e1d5c1794e5b83b2325c64885311cb6392c6a7500188d6146a7ffcbff1b6e257c23588bf04ca3e567ca84909d9304047644c899c6226646444ffd98fe345466c877303ba0e847fdcee903fd3fe65e782549fef3394675890a9feb30a43db89e30c213fce6d58f029fe32cb43464fef9312364c0fb8d730b860c8a7f6cad710462fda5ebca130afa0d1425a829f124a09940338bdf17ae2f327f5c6710af93fa62be867112493f9e70f86869fcb24845a34fe3909a271a7e8cbeb04d134f669e83529d87030c4268ec29ac71d9c23886a70a521f044348d1f17420c3c09d81d90d023abc418863f018625944e3884d168e2c141c88d631fa226827f0ce2d19be338419e4fdf8a8e364c39e4fbb9c3a3eea737cd151cdd3dae1a98c3b186621946908e4d0cee0ae41b8834304521104662887f1ed53f760c18b9f08b22c2a746ccc512163a3429e4d618d2e14741f680e704be066c199802b0d8e27ac47f8869061e1f046b085290bda1a9c3b384709fb714545cd8a109ca339447eccd511ca53f5e41f84729fab18fc1414fd3983638746c18b4f02ca2b5c4db87e31ae6366c4c44fd191660cec2fa8edb9db61aba7e7ce29167e31ac32e4fcd93963eba6acc3d515d621c43e68d589e670d4c7998d609f9730a4216810a9f93338466e8d190e22242a72ac6810472030c4b289c7109a2d1c58283911ab7356c72a83529f8f08e43404d5d98ba3abc0ec4d5f9932325c64883d51abe0bcc5cf88711aba2c2a7e2c06d1b2a25526a1cd1f1a3a34ee15c8d3b1c9a350a7e1ce13027a22f44a84ed582023b527e0cecb13413efe2ad84129f7b35542ed853103b13eee4a18e889f7301944c186989a9730447118bff1b5e148c6a54fb789ee378c5494faf9c4636dc7d74fb591e61bfc0994fb39c863454173809716653ec67218d1505ce2aec5994e9f81a622b45ff89cb1d3d3ebe4d88dad0cd13eb670b81329f57331c70987870afe31fc3978e291f46399c0ee4fa9945622b27d3c2b90e693e960dc895915293e8e66e8cdf04ad3e861b88b8d19e53e7e70a88fc9f3b068c5674f9b9992388c66d8b8713ee17c44628b329f33388c66d843f0be13bce1fd898e9adf0e4477f825f03360ccc01586c713d635bc4348d6b1de5354668d84c11aa20d4a7cbc4731f2b20fc1bf4ebd9d7a263a7c9ce2319b616c404b82e70be22ccc7c8cebb00153e3e2988e4b0ddd3e360138701167d3cd60dc8f349f1719c41814f4d83723d3276bc9e50ca23b5c26d4f0389e23c0c1f84f8990d204ea7c3c429018d3b5e68f8ed718663e1643283531c9a3e0e22082b906853e066e18b929acb35941074f7d8b823df275fcebf15d93dfe29d84b31efb1ae44ad8d429ef327946788f79041d3dee71582589ef30d4c5b9823115e63dde3ff82989eeb213408e4f7385ce1a627b8c345001230e27b7c9b50bd93db666e8cdf10153d7637483b31eb93dae68a88f89cb301ac72c4f699e8a136c32889e49eb316e46728f589ecf38cc2024f659c662e4a7b1cb7301a93d862f281f49ebf165c4564f5d99ba337c6708f431ea214ca72cccc71baa1ba430e8e5900993d6e6b085ec9df73bec1874ef98d4e3be41874f5999d6339c66686e9024a12ac1b88753048e3d0c522804c9eaf1a9c46b827e9e1b3c344f24eef8bd233347774f55934222cc2fa4f53817a130469d87349ddf27844338eef00b53d4673b87529e9f1a9c29487c1058a01f40618b63105a))) (q (q (ReplayFast.packedGroup 6 0x44b607c8c38a25707c461c51298bfe30e2893c2051b3944965bc8d9ca2470e146ce512184ea2fda88fc58317ed44765bf9046a23710748235119943a411a88bc1571ff144562b58ff8a227246c7fc51118cb63fe2887c6751ff144365218bcca21706545e651098b522f32883c8c31ae544163098d72a20701cc6b95101937a40c287fc16f1a4143f61c48d20a1f7161c69050f9817e04e287bc9a319e543d63848de8a1e7121c6f450f193b23312877c1d5193943b63758c9ca1d72a1c64e50e981122e82873c319174143963718dc6a1c7083c54450e192ca030a86fc50907ed437626881449aaf2d346ab4fd39fde3f4a72cce1d1cb13e6e7218f9aa05338748144eb98cde33647098e430dd202bc75c4f359c523cd27c6ce291f193ed670b8fb4a023391c8084bdd9c262f727d9cccd1f653f2e7218fca9feb390c7fa4f5d9c5a3d727c0ce331f01436e71a8634a1b338cc00250d79c6e037286ace371111434e7218b32a1a3390c3fe50cf9c861e3a866ce4308bd432e724824ea19338b419e50c79c5a14ca862ce2d11c1430e71689cea183385c56e50bf9c6e0b7a85ece190fa142ee5fd8a0aa173384c4a850b79c32178285ace19007542ce70f89eca163387c11d50af9c3e1902856ce1711e542ae72385baa15338cc2c550a79c8e2282852ce33126d428e7198172a14338cc1c5509f9c2e028a84ece35137d426e71a842aa13338d408950979c6a084a84ace2908d1424e7148b3ea12338a412b508f9c52016a846ce290cb92e865d08512a117391c5a850899c8e1bd2843ce4701e1421670c8b70a10738644b950819c320f6283fce3d16cd41f670b8132a0f7385c1a650799c7a087283bce3d0c4541d671e8436a0e738cc0f550719c8e0ed2837ce470f5141b6714809ea0d738a425050699c522b12833ce29054541966d08970a0c738b426b50619c86042a82fce430c2141767248462a0b7392402950599c9227fa82bce491005415671e87c4a0a738f401750519c260a9a827ce290d45413672188bea097306c4c450499c262932823cbd112f9411670985aea087384c35450419c26067281fcc3d11e140f671686d2a07738b453a50399c5a21e281bce29101540d6721804ca067384c0ee5031987a2d6a811cdb7204540be6728e39146540b66738e3b10dd3a8e7118ea29ff330447fc4fd19c3a3f427b6ce291ed93e8e7148fa29d1338747444d699c4635a2771ce331dc53ede7238fb69ba7320c6e94d739b0635ca756cdb91d593f167238fc49fbf385c7ef4eab9c863aaa753cc0f1d4d3eee6688fbaa057390c1d0502997d636c45a7502782f2292c4e350258ab61ac2811ce2300ce0aac33450099b9e40226acd00d0c92356419d81d89e0b387c4814d5f9c3e153a79eced51062268411c863f0d023cf4459828f0bea357c2788f0503b13a166ea8e1d051a3a12810c26f1aee404a80fcd1513e93986730898ea03b0fec435501588660b127b5c9cb17fe3eba798c8b91e853a7e2c889c710222132809c109021e04ca80bcdc7085224627edce2d02493a7638a831b173a3a747ed4f9d913624a423b8f9ca03300ac7eec3331a87066c6a6c25f1dff3bfc07383ed1a9a0d0c6a1851d1fba1a5a765cecb134139361f684ea9dab268476a8e5a9e831e747e6c0a51cbf187c6b7c5d11f831d2469dcd3b09063f026b0c17b1d8f3b1c6b090051add3f7680283909d8f3b5c6b04d3b808a20c42298d3a9d5f3abc418863f18c60c3a5e3c1d918b62f1a757c1d918b63aba69dcd5d061d3cf6740830e9deb3bd479e8d3a9deb31841874f3383b231645e3cfdb0a622f1a69dc1d918b23aba7becbfd1c3a2fac5398da50cd93de672382faa01b3a041478c63165a2e7c5854d659aca21f46b28d5d106201143a485d10c3e02943ce8c91201a0e441bd8a891ef214ec7be8b1913ca34ec1a18f330bda2c145a3884d138e259406182390d02322c740828f18c626840ec8ef51d8e05143778fdd1cbe2cb42ab8d5d14563f34456500f98ba3f6c5e3853103b140466df83270b753f3657884d9112e1dac6058fcc9acb328c6b24f7d9efa12ca80dc31d1816272c23a4d659aba20c402287490ba2187c052879d192240341c8837b13ca34ec1a18a891ef214ec6788d650ffe406c808901b1aba20c402287490ba2187c052879d192240341c8837b13ca34ec1a18f330bda2c145a3884d138e2594061823914561a041e582a515123de439a853b1a4219dc1b884490ea63a041478c63201e3d046ae823914561a047bc853b0966322c740828f18c639344ad86b904de2a5c26087590c322d744d088ad017a406470c80d30eae076477a8ec7028a1bbc7ee8e5f0ed62cb452a8557112e043c6bc821d17ca1cf27a0c8651866298c1e284c1017a22b435c90190b82158454b8e1901a61d5c0ec8ef5028a3f7472f876b165a29542ab8c4d021e225a808d0110b9a3d02808c8651c9a1ae4260842d1e81406e6ae8831008a1d242e8861f014a1e74648900d07220dec4f28d3b06863ccc2f68b05168e21344e3896501860f2c1528a891ef214ec690867706e211243a9901b201e404480b8d5d047228ac3408f790a76322c740828f18c630cc26089a10d72170458c8a9703b23bd476381450dde3f743858e5f20262cb43b585571d3d405e4328e4d202e1ae461884c0a037) (ReplayFast.packedGroup 6 0x317e74e8c5f0ed61e240c14c5f98b6317c6a2528ba40e354a944d0071f394a1e3408f54a50b481c8aa52839dba482a940cdf3242d49fe0c38bf5147149f64dc90c6a4f72f245e18d58a4f3482c6458e9aa4ef30dc61a85c11a8149d65e48bcb1d3a3c5472e4f2f9c523754797501b9c46406a777ce431c523bba7d7c68f1c26302c7d78f9712a149ce7218e589d27384c70e8e92a4e336dc711843b0cd13e4e7218ccd1f253d362ce8e291e993ade7098d151d6d412e6c2883f001a412a937cd850ce22e24825526d9b0e19c440287909e1730ec0b08ad91e1549ae6c380eb14021e42934cd851592103482552679b0e2b2432b8790a4cb180453c80d6a4c710a426e80d6a4c3361c39d80550f21497e6c2867b0fc6412a92ecd870cf611943c8525b987623b429f8f0aa17723b42b890baa4b323b444080d6a4af36140fb904aa4ab36140f2904aa4a7361c1288790a4a330ec1a38f0aa49f30ec05b8f0aa49b30ec39c8f0aa0cb0894832524b923e42ea924c6db01ad40466da90109f6324b46668fb09cff334470e8dfb18fe375470987870afe271473f82fc9f4b375470e859d1f493a4661d87111d21491e6428e1506ad3e7e6428f9ea48b321470a8746a487391435a52419c8a06a291fce2719be06da91ecbeb1c3a206291dcbeb1c3a2d3a743cc0d1c463a1a78dcc191e353dee60c8f7aa473304c71c8a7aa46f39145b752359c4e08ca919ce3919ca1a225dbce15176e2672918ce15176e03ea917cdb71c462052916cdb71c46019a915cdb71c4611d2914cbeb1c3a2d3a913cbeb1c3a19b2912cdb71c460992911cdb71c4619a2910ce2319b617c290fce2104c548767208420a43738ec67384cca433384463b85b4a42f375470e89909d6b387475a52159baa387454a4ea99c3a375475452139c3a375417e52119c3a37542fc4e8399b2384c741520f9c7233941454e2b99c238ac675888e977733847158ceb05c938c67188bbb162d374e6c088ed105e374a906cd810cfe374a702ce2519ba3812701ce2519ba380a703ce2519ba381a6b0c9a103f2358438387ea9d93268476481f8a00f26846b090069dc30fc477084770b6d355e1f88d5701da19aa78ac1d91e2a1bba7c7cf8f03b13e767ce81d8a417076419d83d4a413076429885da9d970bcc44b86d10aad354e179889710e2354a7c4c2f30da205127b1c3531ec623e27c1cf8306a535be1a983db06c93f361c885911f9a2c140304e4d872214747264f019e020e427a0cf4106f60e42794c17904fe35347944e5f9cbe0a940bc4e9982f2353474c4d439a861ca413f4f7584fe3dd46b74fdd861e20b47ee84331f114066187807d203229a409d4fd5861e22b47ea8eca9def0c3c77b813aa40f00d43775205898202f435c88e89e4f3c9c2604f47817a21947a388e89f4f3e9c05e4eff9dfe19942c852039022164280ac82d00fa3f7480a5201905a01f469d8b63098d47fe4168b6301853f067e083cb10593cae03e8f2b1a753dde4f28f77046134fe4f288f91a7e1942787cf0f13c947f64f2804f01253b1e51d82309da33b441184f5f9d8e3d7a5fbc83f0cf22fda6b9c83f0a3e35ca8fdc83f092147e641f804aa3ef20fc5a051f5907e24aa6cec671083236728f9c671021a35ca8f8c67104d547be33886f2a3db19c43cc51eb8ce20b028f4c67104f540c60b08111206134860b089331a41479e0b08ae3027133ce0b0860319e533160b0853d198947960b0875aa3c705845ca51e182c21b228efc55b0e8a04e28eec55b03fa33ca6e3c55b1116371a8edc55b12fd47662ad83a2a3af156c40b51d58ab6133a8e9c55b09a947461fd83550271473e1fd841119e537a61fd80811bd12e861fd8713174147361fd80df1b8d472e1fd83b8a3930fec59151c787f603328e2c0eb135a36728e1c0eb02e22fda5e6c0eb129a2f327fcc0eb06e63fe28e0c0eb064635ca8dfc0eb161946f60758770a37703ac0da51b981d6098261ccac9133630e28dbcac914462fda756cac90b1a3ab28dacac9052546ce5648168a3632b243b651af95920e028d6c601050e37a28d5c60111d6331264ec6010bd632728d4c601091a2e828d3c601039a371a8d2c6011611468e30088e6a34318040dd519f8c020b328cec60114d9466e3008b34a33310a40109030a32f10a433b8d20a32b10a42a68138a32710a44488c9ca32310a445d8ba0a31f10a42df518d885208328c5c4290385462621480f6a30f10a4542518588521ee28c1c4290aed460621484c4a2ff10a45a5503f8e760d2c81f50478e760f9c823517d8e760a7c5e6517b8e7600da8bcc73b07ad45de39d8a08a2eb1cec3a151738e7611fa8b8c73b113d45be39d859aa2db19ec2048c38a2d719ec00c8d9ca2d319ec3508bcca2cf19ec13c8eaca2cb19ec5038ff8a2c719ec4db8d72a2c319ec5ba515f8cf6229a8aec67b05f1456e33d878ca2b319ec0ad5157912e0b3c1af5155912e13442ab5153912e2bac6a94ff196161dac22c81829d3b2c2c3b58ff11d3945464768a211a41453e476801119e545364768aa91bd1452e47686331989452647682e91939451e47687611b8d45164768940a28723b4280514191da073a89fc8ed0efd44f615f903ea27712e481f5139973240fa89bc9391d5944d65128eaca26705d47565131904e3ab2897c7f31d59)) (q (ReplayFast.packedGroup 6 0x11c4778934b19e235746708cdd244648ac6cf8daf1b4636ac4678619078a3b849488cc7270a3f8c7808d5b253e358478b938323fd4e1687082390d023d529c1cd150432091499f93819e4621d29b9d34b19e24abc9b95379a69633c476f8c0b179e35649bc813d13964dfc915837f1fae410a9bfc5c10c320f146a0537d9a2a49ca9bdcf0d1e8a2c6440f90051816403472e93791e2a3b6c7aa8681047243847f18f011ca248ac5309042a6f3207c605813d208539467288f5aa6ef4dcc58c8bff1922272c7aa922b0d0208e48708fe31e023d6c728c619078a39429bacb6d200e3e729b9cc911e8a3c347aa8f5b0d024dc67808ec39d8608e29b7cedb24154db6645900d1cba3c547aa8eda9d7f3afc846536b98c63a049b4cb9f1fe14d36704924ca6cf003c961535fa4163d5476d5355993e328c3ab80d326aa4d7c7868f45103e32446b58bcf1c6e318c6718cdd1d022d6404a8d3d26ce3b8c706934d24063f8c87082390d023d5476d920b1ab243745e2934f1fe14d9e786810f1e8a207c6488d6b08e22f3c6318e81204e438411c86811eaa3b6c9058d5921ba2f149a78ff0a6cb33246fb89d30e3e3de4730932ca6c733246fb8543269a3d847048d6526c31c7c9965351a6a23b8a9afd00d22aa401c7ce8c8b240e2db48ab8e8118c62f147f893579e1a3d1440f935717de04f4821535d862e2034831535b9e22475466f8cdd18ba3e8c9acd08d06ba372a9abcf0d1e8a207c9a25355992235ac2388ef1191640347ad9355269633c476f8c911ad611c47788c8b1c6e35746718cdd1dc64d5c94f929521c22d6404a8fe325264d4490153579c6e33746718ee3179e32448068f011fc6438411c86811eaa3b6c9058d5921ba45545ac80951f9a4d447408bc518c63fc49a58cf11dbe3e9c2e0881f269d4d569a9810f252a4554780920b1fc63b6c8708fc79f8e3d529a9cd6b08e2357472f9027256f4adc78053519c1a4d329a7cc01027a410a9a2cc0124a304f4824534d88923c1c09791e31e76150c6ff8c631bee4d341a089d31aca1a6c9288cbf26894d366fb933d1ef234bc34d8d64a69735747f28f411fc64ada9a4cce319ba383c85453478be6440a9a2d1ad24c7361c9314cf1a1c633c47bb5343a1824d068f58924a67f0adc908533d99c6337c84c533b992a324c8a353399aa21a5a99bd0050d2d4cd66048c0d26423c0a96fce090e22290492d92dea6671d6430c912ea66337ec908532f9c9a1a5c9978759176239340ed86971e1a3d1427c8bfb26622ec472681db0d2e3c347a284f917f6370492a81371a7e34542568492a663395c68c8d130926215c69f532f9e1a3d144c98bfb1cae39446898d3f1806215c09b9000a65b16c4910532b991e32346e3532994ae4842993cbc317923c546aa53259b3e37d46f793211ac22ffc991c43b24494c867af8f54a63f325c8cb4bc79a3a43aa799d00f1e662f1c8a3531da10e3af4815531ba4123e3c8a98c8b1562355298ccccd0dd240d298bce49262634fc66693158dd2434a989c95f042a3f62988c28d146a455462f530f9e563f8c3b38f0108e23cf47788eea9d8b3c546aa4f13a4123e3c6458d549a9b35340fd87e51e2534ee69d800f0be63b126b8cd711a754c3656d9240a6173cfc7ea930b1d2a3b4a985d20917524c2c9508ba91b0636dc2478d7b261a204c5a491b122ca48ac091812d236e311c61c530d9af6123c5d48d831b6e42e453088ef24560dfc6b98c2517ed4c2e6aa8c8b1f1e145c4e5813d24560dfc7eb90b8a547482c95153099b56489a983d2ed1d114c1676f8f0ea6073f8c7ba81351e554c0671b909ea5ff3f5c97ed22725f7217c85c52f99fae42e295dcdc325754bde2869074a5eb1c2c83a52f39c0640da978cdad20f94bbe74b859525db46441fe52eba1724ba642f92e79b56489a972cba921714b8e5da9050a5c3482c74d52df8bee3de296ecef121c247fc96d92c3204d4b6e77890e123fe003c81352d9a40e3a6a966d20b25994b5e66392d59bf63aa2969cf8f24122ef46aa52cd9aa64b348a952d1999637ec74252cfa1ba2db49038bbd1f114b365de8f149e833f947a08fe321c23cf2965c9e324a94b2658c8c310eb2167c8978d9524594b1e36e8eaca58b371492a52c397624b066bf9102a57f220c5d98492a57b10b48974f7f8b823dfa95dd0d91f0213d471852b99d2a3b4a95bd0e1253d4ad658c85c1237e393c7d380231b7644da959c8f521394ac677b900d25122db45e18ecb19164a52957d2771dbd4ab68038dfb1bfa3b84955d20b17922f0c95152a9a2aa3b2c6459206a54f3064609927f23fd4a966098c1520f21fd483b52a3a2a6354c6458f14a5432f247c78bc3191648246aa529f84723cfc340929d9dba49ea94dd00d229d4a6678b8f83251f4a3c72b5297978635549448bc9240e3a6c8068ef71e2a1a0476e5295a5122f24903915322aa3c548068edb1dee4a1a949cc37186a4a467d38f53251f346c7294e9d8a46233c69e8f16a50b3d7c7aa8edb17922f0c72e9279a4f23c52946d28917962f245e1928d250a2f2c5e18c93191609243278e9d1ebe4a0c74d52858eae0b5c9038e9b18bd4a369448bc917864a349448b6d17962f0c6498c8b02963b2c74e528da516454c8038bcb179232349468edb1eaa3d7c0698f9d250a3a72946cbc91e29) (ReplayFast.packedGroup 6 0x443c74d8ecb1396092490353999e1a3d1458c8ed72732401c7ce8b6d1e8a2c646b58471201a318c6308619245a36546c98dab1b5a4f04770938f21da09249cf8ecaa73308e43408f551db64f046d6861924593e1636e93baa72737ec10c931c9f633ec48ff52839e8647fa9e0d00d24164a741249154a1bf3d6c3b384711de24d5486f8ce52782437c71c8ce526aa35748068ca7049232b40a592831eb61d9c2388ef1269633c476f8e371aba4ecc78086811ebe30546ad929f25624abc55c8b59012a2a5c77592032526414c6b388cf01323a7478b52839fc6438411c86811f524a0c87082390d02357494f934b19e23b7c7ad8e37201e36b40878ab916b202549a9930f1f9a359c04c8723093a3c4473591e3272a38fc9c990e104721a049a58cf11dbe403c58c89931f0a34f49cc8787248a18641e29290a7334d2c6788cdf19ba4e548488e3f0afe13cc7e08f1717fe233c9cc53938b823e9c7aa93931f0a3c0c1bf8c0523ea40a29e0d297253a3c0476d8fe321c208e43408f54a77f137c9decdc3225d4eee6ba8bb3221d4ee66bb8bb1081e440a8d0cd93221d3e169ca900f19c633747069393086242946f09245269633c472488cf078a3de478b89d31f0949169168c051eaa3c0a74ecf11276f10c49ca50df9eb61d9c2388ef11c6e338c66e90df047243847f193b7192e329c1248cad1e024ac40878b5926a63a7490153b7a1be08e48708fe31eb61d9c2388ef1269633c476f9355252e3c0468e8d1f1efe437c11c90e11fc63d6c9aa876708e23bc494b8f01200e3e7468f8ce727664d2c6788edf1c6e40346718cdd18ba4edc74d9207248a437c11c90e11fc63d6c9aa876708e23bc494b8f01200e3e7480693b71d36481c58c8d1f1a3a4a7476d934b19e23b7c619933d05ae4c849bc9386a48b394c9228f5f05ae4eac0878b59012a409c90191a11f4d491658c8d1f1a3a4de49c3533d9fc63d6c3b384711de24a5c78090071f3a3474673934b19e23b7c71b900d19c6337462e93ab021e2d6404a902724063d4c8d0cee30a8611248d08f07267a359c1a09244a76f437c11c90e11fc63d6c9aa876708e23bc494b8f01200e3e749d9934b19e23b7c71b900d19c633849d08f5f05ae4eac0878ab91aea4c3c9d191ff276b15fc7a753a19632347c68e937927413fce68f8d1d274b4eb47c150df9eb64d5434093b31fc6438486f8f45274a4a747aa8edaa1bf1a0486f8f9d1eb64d5471b900d18c6338c6308cdd1e7a3fcc0a582d72756043c9a98ee3193a150a7f9c6811aba3ea47ad900d1fe6329c1248cad273a4a0a7f9cf3d1eb6357494f8f011fc638f49a58cf11dbe4d5471b900f19be318c6718c6119ba43ac8c98f11044e112485e8ee302864d4c30b89bb261e4e548488e3f0afe13cc7e08f1717fe233c615905f13261a4c2e091bf1f4e3d5491689c51fe54eb69d68e56a53b40349d88e5ca74b35749d98fe321c24a7c79e82491eaa4dbc9d253b3a766325c94e8f00a767403472e8f551db64ec678a8bbd25c14ebe7a98fa7275b30cc72953ab96da3b2c8aa8bbd240d4ea682c9220a74f2ff481453a59e023f8c71b900d19c6338466e91551d36043c55c8d7526a64c3c77189dd23a64e8c7e0857f1e854e8e5d98af5221d4e869d08bff24554e869bc8b1917fe048c9168e531b2a364c727939f81b2443c5fa912ea70f2ffc4e5922aa6f318641e2937b9ca6393a9cccc2b20bd4a0e9419154a73b357494f8f3d1c6e338c66e810f16b24d4c7e68e9d9dc64e6e6b38f0708914d569a58cf119222f3c6458ca326aa4e6c1b18e9d1db64c849b98a97273a3b6c5ff9334a73b3d6c76f939d1ad611c47788e37269633c466f8ce319ba43847f18f01182a304c6ad929520a6043c55c8095119e4d4c77592931e2e3b8c2798431273227729cec2390d023d529cdd355192232846518bcf1aba40349cd90071f3a322c9058edb2642481c5e49376a73743749b5939b273a322c648937aa73b3d6c9ce8bad270e4de29ced34b19e23b7c6058c9126f23b6c9b9881f16324e145309042a7373ea4990928504723b6c8708d591fc63c047ad8f0d1e8a207c6009388a7333c44846538fa1c23bc471b8ce319ba3c7479d8ee3204e185c4dd8eeb272634f299acc91200a3d54340823921c23f8c7808e5126e62c648038f9d191640349168dad22aa4ddc9034e9da01a482c6ac915524f635ac2388ef11c6e35740878ab9012a3a749cb8eeb04722ffc7d44e9da69633c46ae900f19c6337474e8d5d1e1a3d1458c93351e1a3d1458c816b1ad611c4778900f19be338c66e90e11dd6409c77189dd1e224e3c2aa8787211a38fc8148f031ed64c829c7d0e11e1a3d144c98ef119be33747d190950afe13cc23c8e3f271e47fa99ac2391ed63ea274ecf5b1e024d4c9878edf1fc63b8c87089dd04723c443408fa91eaa36b49c893951c7e40a478189c50c3a3e9c74e85c1163248b29cbcd6b08e235746718cdd272e3d6c7868d3d266a4e541ba8e6b1dc6409c870823917fe3ea29cbd27b1aba3c047f190e104722ffc7d45335a01e271421893351a7d4e5666f8cdd212a1554846539399be33743c389c521294e460b58feb26fe2494916538f9a7e3d5c9c6cc2b101a3b329c5ce6d21214e2609e9042a70f302c76d9373103e41429c1cf2524254e1676d90071ad6)))) (q (q (ReplayFast.packedGroup 6 0x4abc76d826f16323d543409393269633c464890e11fc63c049578b1924f63b6c6ad8d6b08e23bc465190071816437c7178e3719c6338466e895714aa2b443d581bf1dd647fc7a78f571e2e48b49928ccd1e8626ec7ae8dab05a64f5c9495393a56236b49168e4927263bac9ad89dd01323b8c9a983271af2257494990c12406385484b834124e23582972c239253e1a0497290df1eb63c347aa8f451db62c649ed8d58a5cb3d5476d8c911e023f8c651936b1816437c717900d19c233749058d591eaa4b949b58a5521bd4b967e0813d13963d0c0688f1d25ca302c86f8e2f1c6e403c66f8cdd12ae06fc987922b212242341bf8b2b1c7e47d49f052e5a2aa3dac1bf8fd725c94f8e6708cdd1e863f029f0cf0327bf36ac914539b903e302c5d6813d21714d566c99102a7b706fc9c3528399c233749415393a69633c48708fe31e024abc0b5927b1ab635ac2388ef11c5e38dc29383b7056a231c24b90291e2e47fc9a992931dc2333468a8e0d27254f5e30a8ee11d8210c490850dfa1be4f5c9ed93d5200e4f6c5de939d21ba482c9038edb192e3d546b5868108e208e477890e11fc64d549ce93db177a43749038c97178643847f18f011eb63c346b58471195a329c5b68e371572185c1e0871d22ae409c9018d3d273640229aaceeb26aa437c9ce93db177a43749038c9717863c047ad8f0d1f064d2c6788edf24163b6c9da8b1904de35ac6568ca716da4f5c71b89f922ae35d46d690c11542480c6b3809926b62c4c69f8bff27b94d569aa90df273a4f6c5de90dd240e325c5e18f011eb635ac6568ca724162db49eb8e231c6e39449e490b722ae27545ac8f19271d4f565e1934b19e23b7c9b58c0b17564e7c40f879f10262d248d8937f245a48ac6c9916501b2048c7b84bf9a3622f0c6ba8dad22ca48b48118c4318714f26786934b19e23b7c76d93b516324f246b4922d1a7e2fe46028ee11bf22cac9ea53c99b3e36bc6d58d3d1dc227146638b2b27914f76989922ca7773b8c71c860b277647fa9edd35527ae437c9ce934b19e23b7c80692e11db64ed440f8b6d1f124d5c9b553d9a13e352484353d1a00a3b5c780535798162ea4828539da00e3e729ebd3d7273a3b6c9e6c2390d023d529ebd34b19e24d5476f939d1db64ed454b8e37201a43847f193d7273a3b6c99090df269633c476f8edb276a43849e6936b103e4d5c600939ea6af437c9aa90e1279a4dac7ad90071f3a2db476b8f0d201a3a6c9e89356a7af1d9c9d993d708e23d7c60a8bc318264a247788b6d252e32ac6538cad0c9e3b2c5ac809520a6480c9498e491ace37dc4248f61199248829ebd0e11fc64d2c678935521be3b7c9ce8edb276a207c8068f01192e401c7ce8b6d27ae401c7ce934b19e2437c76f8edb276a207c5de920721ba4dac600939ea7af3a6c7c4920726d62ea49a253d58c3a4f229e9c18f21a54f4632793651d9637dc04a8d3ca6af401c7ce9357240d4d968038f9d16da35ac2388fe31c6e40346718cdd1956329c656864f1d96043c5ac8095204e480c69e8d671c1a21243918f611cd63b8c9b28d27199248829b2d36522a14f3e37490c6a79b4d547ad90071f3a2db476b8d6b08e23c347f18e3719c6337486e8f89177a481c6558ca7195a193c8ab810f16b2025481392031a7a359c6fb8e0d19924d9442487231ec239ac8a892211a4e3b8a9e5c5cd085a270494853c999be33749c19094a08b20348305043a0862fbc82253b5a69633c47a292af1e1a3d547ad8681047243847f18f011a3a347c7bf539da69633c49aa90df1dbe38dc6ae900d24f6482c970929d21ba325c6558ca7195a4dac5d5939d26aa437c90590dd26d64034970881f18024e7a9cec5c11e8a3c347ad8f011fc6438411c8fa90c9e45546ba8b59012a4e747e68fa71c72359c6fb916510922d247b0939f17f2303c91083a51e2d4e7e5d59050a1bf437c78690071f3a3b5c6b584711de23d144c993551c6e40346318c611f064e7c6a88e571ca64ed476d8f550d0208e487093c921be401476b8f0d26aa4e7c72b8f831aa2394c9da8edb1eaa1a0411c90e11fc63c047a28b191ca24f1a9e4d321276e052c16b8d3f21d64eac788810f1572409c7758fc9272a47fc71f846b180630ac76653c797fe4f16091922a9f9331fc8708fe31ad611c47788e3718c6338c6308cdd0e223b8c4ee85430892474c64e8f071f92329c656857f1ace3bac1e09202a7873c347c18d511ca63d1458c8dad17fe408a9dacf0d1e8a2c6476b8d6b08e24034970929d2782052c9da8dad17fe408a9dacd751de238dc6ae8ce319c23ea411c90e1021e2ae49d190271dd647fc38893b4a73f437c7868f831e8a3b5c9aa8c331ca64e649cf8d6b08e23bc47a28e371aba40346708cdd276e3b6c970929d27823e146538cad02963ea411c90e123fe3f8c63f87731a2a27d43a98b591e0e4e3a9cfcd3f21da30a476d900d25c203646e092bca1db401c7ce8d6b08e238dc8068c6318c23d54990868102960b5c11c90ef275643848f18fe3021e2d6404a9027240634f470689d31bee1c7c7bc538f9ace480a9dbd0071f3a35ac2388ef11c6e40346318c611eaa4c84340814b05ae08e487593ab1e222ae404a8eeb276e34f29cccbff1e1a401c7ce8b6d1e8a2c6480693991c721864916922b1b2a364c6d6912f17ea) (q (ReplayFast.packedGroup 6 0x27e49e1538fa1c23d6c76b8d6b08e23bc47868f451d3a437c7178bab14aa47fc94193659c72182c8878d7d204d4d6666f8cdd18ba4d629cacee9055a434a9e1cf0d1e8a2c647c18bbf201a318c74090dd22aa3fc46ba8dad18162eac887922d2046310c7ec53dfa7be3b82958cf0d1e8a207c76b8d6b08e238bc66f8ce1076e0cfc85c8d3f1eae38449e74e9da1be4e745b6900d1d3a3e2495893c3272a3d6c3b384711de24d949b89284a6cb437c74e939d16da3e24958900d25c23b6c9e19365148e4e547ad930f0ece11c49a58cf1201a3b7c7178e37273a2db46718ce119ba4ecc7808f5f192e339468f8f3d1fe60b5c8708ecb267a043c04a8c33204e3d3c7298ee30d663e9c0978f171bee0e9470691e30862421a9b2cfe321c208e43408f54a6e3052c94b5395a01a4b8476d939d16da3b5c7868f551ad63e0c87693b726421a042388e531a7e0b5c11c8ef118663b2c8708e570d66043c8ff8fc99f92409a9e1d39d16da3a747c492b1201a4b8476d90df269633c476f93b516324f0c7ad876708e23bc49ca929704923b2c6d681bf17fe48b29cad39527863d6c8068e9d25c23b6c7808fe321c208e43408f54a72b403474e92e11db64d2c6788edf276a2c649ce8e9b21be325c90381bf270d4b963a993759cee43129e1d39d16da3a747c492b1201a4b8476d90df1c5e38dc66f8c6318c2337476b8f55273235ac34093c308e208e47658ef1028609248758f112122291c7754e9d992235748068e9d1eb64dd474e8f5b269633c476f8ca31916324486f92e506c6291c0df93951ad611c4778934b19e24abc94a8b191b5a2ffc91653959e024c3c7f190e104721a049ca8f551db54dd69ba92b101a63ea49429370a72f36b48aa5395837e438411c8681272a3d1458c8f551db64e5a9cace2f1c6e4d2c678900d19c63374905939722aa2c6408780950b824d4c7d38ee313ba474c78893e3272a1acc2188f16a79b3d2c7714e9d992235ac2388ef11946437c7178e371aba40346718ce119ba3c3474e8c8b21be4b941b193cc9d3b4dd4958836301a63ea499082391db643849059155148e043c04a8eeb1e9e409c69e86b31dc634fc74e89dca79b06fc7868f4516324e7480693cd1e8a2c646d68bff24594f368aa9387240d4e5e7118e37201a482c8aa8dad021e02549cb922ca6eb43749058edb1c6e32446458ca3193e4dd480393211f3a1d5c903915717923d54340823921c23f8c7808f5b1e1a043c5ac809526a234f2958d00d21be4b949b592b125c23b6c9e693651eb61d9c2388ef1273a2db49588e2f1c6e40348708fe327663d7c4ab8a5515a21eac7758f571f623c0494b8ca7195a193c765935b16b202649c74fb1a69633c466f8ce119ca339c7f992831e2e1d4c3748e7721914d969ce8b6d201a4ac49708edb1c5e38dc6318c611dae3c347aa8d6b26421a0423882391de243844ab8a5515a21eac7758f571a7e1ba475f8ecb26b602548758d3d1bee4d9275fcd6b08e23bc48ff8d151992318c630864f1bea43ac8778f9323a63aec69092831a4e434a958d2b1193e328c6ae900d1d7e3c346488d6b08e23bc46518e2f1c6e337c6718cdd21c2295494180d11e3a3cec771902712ae1eac4dd8eeb1a7e3ec469e4ebf84721a047d48f550eae3b6c905915514aa3c347178e3719be33744ab87ab021e2d6404a8d3f1a7a4d4479593e308623afa958cca3192238bc71b8d5d19be337462e8f5b25623d6c8038f9d192235ac2388ca3191638bc71b900d19c633848708fe31e022f2494292070eae45544ab8a5522014ac611c929f1f523c043ab8fe312ae295498793e326b30b4c9ac80d0a203043c7a7539b9e3a42329a8cc911ad611c46718cdd1fc6409c9a892029f6310c484652e5a73a2db497290dd1f12482c6458edb240e2f249bb52e5a01a4b949708fb127364d2c6788edf201a4b949708edb276a3a6c880900727363d6c3b384711de2437c9b58a5523fe43847f18c971e02356c97293b30d024d2c6788edf201a4b8476d93b51632302c4ab8ad10f5606fc7758f571e2e48b468a8d9f1b5636b477092b1165649ca880d0e11fc63d6c3b384711de22c649ce934b19e23b7c90392971e02347468f9379270d3ec611c86811eaa3b6a818c21526f54e6e9a58cf11dbe403497292e11db64ed474d936b21be38bc7aa868104724e6c76b900d25c23b6c7aa8681047243846b584711e1a3e0c9a58cf11dbe4ed458c8c0b21be38bc66f8ce1195632b46548ad10f5606fc7ab8d3f245648b486286e9024610ec6d78a531ca6358469e88c9025240c2989ccad19563b5c6b584711de240349708edb1eaa1a0411c8f0d1f064d2c6788edf276a2c649ce8b6d13f23b2c6d69023245a49c47298e49262635846a88d3f00463ec41738d3d1d7604a48805359a33e3c749ac9090a7373b5c6b584711de23c347c18b1926d64e747118c6318c243ac8779193240e474c75d8227273642048ff9283270e14449898d211f6234fa972cd5d25ca43847f18c911ad611c47788ca3200e4dac605934b19e23b7c86f8e2f1c6e337c6718cdd272643846488d6b08e23bc4651936b181636dc86f8e2f1c6e338c6708cdd1eb63c347a28b1912ae295456887ab037e3bac8ff8f4f1eae34fc916901b199a3d0c4dd8f5d1b3e36ac6ac82d327ae34f29c9cf0124f6) (ReplayFast.packedGroup 6 0x3d1458c9007273a2db480692e11f123b6c9b58f5518161a0491682391b3e36ac6d690e11dc23b2c9ab895714aa2b443d58eeb23fe3d5c72c8d3ea6af3d6c7868f45103e4d5a9e1cd1b24654f268708e511eb63b5c6b584711de2401c7868f45274612b46be8eeb204e280c9e453c781b235449e38e529cb32cac68a8e589e133c2490b531399c63d6c76b8d6b08e23bc47868f4516323e0c74e939d16da27e498993c324163b6c7aa8681047243847d1915727aa4dac7178c0b17564e4c69e8a5523fe4f146058e2f1eb63c347a28b19103e3b5c6b584711f060edc19f92b1217234fc7ab8a5314c23454774931724554f1677593650ace4f12989cce319163d6c7868f45103e4e745b68f8926d6302c9898a5526ad3e8e7ad8f0d1e8a09bc6ba92f099c7388c7ad8ed71ad611c47788f0d1e8a05ac40f9007273a403472e8c6318c2338c5de8bcf240e3c54875919321ba4f0c76d8f11204a089c9ea936b1eaa42047178c0b17561a04352823921c24ac477592e91f45338e7118f5b1dae318c6308e3d19c639447ad8f0d1e8a2c649ce935b27a238bc7288f5b1e1a3d1458c90071f06302c3d59393245a48ac69f8d3d1b3e368c6d59387024633346ac8e531db63b8446482e71ac2086486f53d1a6d643749c3920699c7464c1139080a1bf433c747933ea6b73d6c802939d26b64dac86e920b240e4ddc76d53b79ca61d646a8535b9ca23d6c7868f451632207c605922b14c2410a9c9cdaf204648b472980231aa14f169ac92829d3b357474e8bc3278a4e4c9ad8ec3269633c476f8e9d179e4a7476d93b5276e4d6c3b3847127264f1474e8bcf1786437c7178e37273a40346718ce121c23f8c9d98f0127a23d7c67282d7267a291c9d58f8522014ede11c86811ea93b0e64b814b1d854d6e9c993c51d3a2f3c86f939d201a3d6c76b8f0d1ad63e0c2388ef126b63b6c9db8f5521da4c8469f86811ca6052c16b86b3047230cc9d590e123fe395c0878fc8a6b7437c74e8bcf27263d6c0648f0d1e8a4f046ba8baf221d4e4e74e8bc321be4e4c9ad8edb1f563b6c5de8bbf17864e746318e81240e43747f88fb104721a047aa535ba7264f1474e8bcf1786437c7178e371aba4034905929d192e329c6568f011fc6438411c8fa90c9e45545238b59261e3f349ad80991acd3eae64b938f9e0242967aa8fe3214a1a027d8c76708e23bc471790e11fc63c0452a8ad10f563ec47ab4ec39e023b0c7d450a5a1c208e29c9d3c51d3a2f3c5de8bbf21be38bc71b939d16da318c6718cdd1d023d6c76b8f0d1ad63d142388ef1148e03249c98edb1eaa4c84340823921c23bac7f19399194e32b4327935b13ba02646b392030f6629745ac8d3d204e455c7068ff1214a2eac6c0910ea733438476b8d6b08e238bc9ce8c6318c23a0490390eb21ba4d6c7f88ebf94aa2b443d58f571a7e1ba475f5393a1be03247868f451d3a2efc6318e81241643747f88bab1af6443a9e2d3c504721a049c98f551db54e4e9c98bff1d3a2f0c9cc93c51e7a3c047f18fc104721a0486f8a47261e06fc9c7934b19e23b7c5e78bbf182238dc807929d27823eac6ba8dad1eaa3c0c916939117d640a47be815f0af6498460f916aa7274f1411c86811d3a2f0c9cc8f3d1e02437c9c78bcf1c5e18a47ba93931eaa3b6a9c9ce3719be338494e93c1194e32b46548b59218a3f341598f191acd4f1674e8bc32732437c523930f037e1d9c2388ef1271e4d2c6788edf179e38bc71b939d201a337c6718ce119ba43847f18f01192e339468e8d1f1efe2c649e28d9317fe48b29e2d3a325063d3c068810f1e3a4eac0a19090a7334e3c74e8bcf21be3d6c78693991e8a3e0c6a88b191ca606fc06493c51b263a8a9e2d10f17de4f129c7d34b19e23b7c74e8bcf177e2f0c86f8e2f1c6e337c6318ce119ba3a049c7939304723cf43408f0126de3fc49dd930f037e032456887ab23423dd42e08f45276a3c5c76d86e9253a329c65690c905663c7478c908d1ace10c47e687b31f4d4ba66058b2b21724ba477053bb948e437a9b7d0dd1eaa4dba9efcee921a54e4e9a58cf11dbe2ef45df8bc3273a318c74090e11fc63c0464b8d1d1a3e481c7bf90dd1fe206fc06491a0a7c3403c66f8cdd212242345958e3f27c14e3e74e90df1eb63b5c7868d6b1e8a11c47788a47037e03248d0936b21ba482c76d8f550d024e3c74e8f5b1e1a3d1486f9393037e03248d0936b21ba482c8038e23179e38bc71b93c9216e4d6c095538f9dd608e28d0cb1918162eac8d0922ca7273d6c74e8bcf27263d6c76b8d6b08e23bc47868f451d3a2ef486f8e2f1c6e4e745b68ce319ba43847f1938f21c23b5c6b584711de23c347a2816b200e3a745e78bbd177e437c7178e37273a337c6318c6119ba3a044fc929d240e43ac86e8f11204a3fc46058bab25623bac848908d165638fc9ef538fa786481c6538cad271e32a46568ca721c23f8c7ad8ed71ad611c477890df1c5e38dc9ce8b6d19be338c6708cdd277632a48708f5b1dae35ac2388ef11d3a437c7178c0b175629541db833f256247fc69f8f5714a6345466686e9272a3d729ddd36b22ae231c21390272406359c04c8723204a39ac8628ee31eae182c11191fea71f3bac9ad89dd0132359c9019359271e4dac8ab895d2776409a9c9c2390d023d5476d920b253a))) (q (q (ReplayFast.packedGroup 6 0x1a047aa934b19e2338c9e8936b1f924ac48708edf1e7a357494f8bad1d3a403476d920b25c235646518c9f0eae45545f085c1268a1e7c5a48063237247ac0548fdf17ca261c83c907f1f9a1d642b08d7722c6393c7b893530be6298c9a4930f1f4e1a7c9b152b199c64f449b58bad1d3a4e749a58cf1201a3f8c9ac8edb1dbe4ed440f8a97177e3c046488e9b268a481a804c5cd26f52efe60a8c1320f12f8640f826f17c13f2667193d126d62eb49a58cf12766302c76f8fc91db64ed440f90509f934d2c6788edf175a35647e4937f268a3e5c9c34fc9975a207c9a25359a01a49ec9708c911e014ece6ae900d1ebe3ea4942823921c23f8c7808c9127654f469ce8b6d21ba3e249058c9119163b6c903933d97924e3a671ce9d201e3b4c8068f5b1dae3c347a2826f19c64cf49e88e2f26b23f249b58bbf195632b465490090c9e2b443d58d3f256235ac2388ef119be338487091ff1eae431493e8f5d10aa294c6be8ee9204e3ecc3889150a56308e43408f551db6482c8aa8d75216e41f47818d9f1b6a369c69e8f6d1d6140266548cad1c5e3d6c76b8d6b08e23bc47868f4507fe3a746ae900d19be33847d4932104723b6c87091ff24162b443d58f571a7e43143748ccd1a2a49f442a8a531b36364c6be8d751cd63ba48139155206a434c8048e3f1c9242ac69e4bbfa6b2338c99e93d11f924dac6008bab1c5e2f3c5de8bbf1eb63b5c6b584711de23c347a2900d1cba318c6308f1521d6464c76d91d3204a089c7aa93210d0208e487091ff25064ac471c93651dd6443c84293991afa4ba650190269f9338bc5de8f5b1dae35ac2388ef11e1a3d1413790071d3a4e745b68cdf19c243749b7920b240e1a047af8edb195632b465482390c9e332487091571aea42dc7708df31f9235d47a2826f1be641f46da8da725d234f27e4cd3f0e6628647ab90c5034a21548128f611cf648849418e391a4e443c72b90fb17ea44bc38f8dbb1a7943b67ab91018a6a3baa85bcdb120f94ba67b68d60a4fb345466f8ce119ba3d748628e3910aa443c73d8bb513e94d669e8933d19c64d6452a936aa6b32ef47ad8f0d1e8a4e745b690dd26de481c7af864f22ae31766ba93a2a7a34cf47ad8f0d1e8a207c9e88bab180241429e8d33d177a338c7ad8ed71ad611c47788f0d1e8a09bc74e939d16da4dac86e936f2416481c3408f5f195608e432790e122ae35d49d191ff20fa4d467868f451aea332476d8ed71ad611c48038f831b2a367c6d88db51b4e3b8469e8d611eda34fc9a88a9717ea2f6c62692bd1fb14d468878e3906d203648138e57233f383468c869b249e3d849104f6d99920e9410c8ebfa442398c99f533d99c63d6c76b8d6b08e23bc49ce8b6d201a337c670933d191632b465492e11f123b6c9b58f5526421a0411c90e11d7e38bc52a8ad10f5647fc7ab8d3f19923d7437490c51a2a21545298ee91f663db275fcf5b1e1a4f0c7a2533d9c7a338c7ad8ed71ad611c49ce8b6d201a318c630933d19c63d6c76b8d6b08e23c346518ebf1c5e467c52a8ad10f5634fc86f8edb1ab230047a2881f17523f0a8cfce2f193e328c6718f5b1dae35ac2388ef11d3a4e745b6936b21ba482c9038edb1eaa4c8434087570472455c8cf8f5b26d643749058edb1eaa1a0411c8ed71ad611c477884ad1dd63d6c9b590dd24163b6c7aa8681047243847f18f0d1e8a09bc76b8d6b1fbe261c9018d77176241f48818db5001e34f43c99350a33f4a0c16987531d82467c73b93d119923d6c9b590dd24163b6c7aa8681047243849ce8b6d22ae3c347a2826f1dae35ac238900719be338462e8e2926b238bc29a8f570c2a49f29accdc9250235dc7708db120f94f4677593d126b13afe6508c9f1946338c74e939d16da3afc86e920b240e3b6c990875722ae3d6c76d8f0d1e8a09bc9748f5b1db63d54340823921c23b5c6b584711de23c347a28fa31dd642dc7ad8f0d1e8a2a5c1378fdf17ca261c83c85611aee4d449e452e9a5d23f7a75fcf5b1e1a3d149e1936aa67b4a748c98e9b1f123b6c113936b1eaa4c8484286810472438499e8e2f1d7d4cf67ad939d240e3c347a2881f18024e227b6d0d31a4e45429c1d3831ed9437e7aa93210d0208e46668ef121c247fc9418f571a2a21d43748ee921a63ecc0c78d64a7a33d6c9b590dd24163b6c7aa8681047243847f18f0d1e8a09bc76b8d6b1fbe261c9018d770f264f229adcf25206d4ba66648f5b1dae35ac2388ef11eaa1a0411c91ff1e1a3d1454b8ce119ba2f942f7907920fe35847248c431bd60aa472b9317a442346400591d304894f165f293939b3641ea9e4d3c920f942de7f18f5b1e1a3d1454b8f831dae35ac85b4fa39aee39665d89346a787300440f8ba920a14d3e9a78d58a79336d469e50b7a16e1c2c2868e53240635443c987591a7a2d7482a50b79eb63c347a28a971dae35ac2388f8320f241fc3ac85611aa2409c729865914c634f25f0d04317c23f7a9abc56d074a40aa989c219267d338e7ad8ed71ad611c47788f0d1e8a2a5c58c8f831d3a337c6708e2319c6322c6568ca9262639449ab93c720aa41d48d08e2f0bba4dac86e936f24161a0411c90e11eae43140d28855234639ec7359145216e4f249418bff1a9648ac69e8c5720124f0c72953579ca2338c6458f5b1dae35ac2388ef11e1a) (ReplayFast.packedGroup 6 0x3e0c6718e9d273a2db480693d11916052c9708ecb1db64c846d68e5120fe4154917875918ae3f629e8d2b11eb63c347a28a9704de3e0c76b8ce31d3a4e745b6900d18c631849e880d325c23a6c76590ef1db6481c9db8f550d0208e48708fb11c923d6c7868f831c721d649a48d511cae35247298f0b0b9a344c69f4fb1a0f22f947ef53d1a5623d6c7868f4516324e745b6900d27a24ac47ad8fb126422ffc99a4fb1993e328c9588f5b1e1a3d1454b826f1f063a746ae900d1db6482c6ac9155276e39447d4823921c24d2483c8be51fbd4f469708e9b1d963b6c9038f6b26414d267248f5b1dae35ac2388f0d1f061d642b08d511cae409c7298e0f269217340978d3f1a263c2a958cf5b1e1a3d1458c8ce3273a403470b836305ae09249e08e9b1db6481c9908e51270d4ede83f90550e164eda671ce9d269633c48068cdf19c2338c95893d117863ec464b8cad19523c047f190e11f8208e4340936f1eaa4dac76d8bab1802482c9ea8e2f17f24f5495893d11786338c7d88c971e023f8c87082390d024dbc9b58f55195232b4655864f273e4eca5fcd1551aea2fe49d98cc91f6638bc6008bab1fc6337c670881f221e42e471c8a6b27c64b947ba4fb39e8a2b443d58f751e2e431468a86e910aa294c7748fb321a6063c8a84bf99aea4bc45328bf910c14e7e7178c011fc63f045e1934b19e2403c66f8ce119ba3b7c9cf8e2f18022eac7f18bc319be33840b5895715a24c3c7ba90c510aa0acc73d8f1d27c64f8471c8d711afa443a9cfcf4512ae2b443d5930f1eea3c5c8628ccd1a2a1ba40d2885514a6466c73d8ee913ea4c646598e3f0c3a1a647818e1b1b564e447e853d5a7a23ec45e18ce3192e3c047f190e104721a047aa8edb24164ac49b7936b18022eac7e08cab1d3a4d2c678900d27aa4e7c9d9881f1692018c76f8cc90c9e17048f591551aea41f48b2836901b2367c6da8e3926a6393c8cf8fa6a69f1f849104fb1a73a4f445de920721ba4dac600900d1cba3c5476d934b19e23b7c9da881f273e338c5e18fb104721a047aa53659f3242129e8d2b119c61d9c2388ef11d3a4d2c6788d5d201a337c67093d126d64d94664934f191632b465492e11db63b7c9da8a97278638bc56887ab262e30546098d5b253e41d478b90e123fe392468a8f57218a1ba49ef53179f6208e43408f54a7874d2c6788edf27864ed29a7cce327a24dac600939d269633c4806934f25c23a6c76d9207027a3b7c98b93b4a7bf4f7c529534fa5624d947118ce327a24dac3b3847119464d3c7178d651db62b443d593d3269633c46ad90df1e2d4f4e7d882390d023d529a7d3650eae32846518ce327a24dac9588e9d269e3b6c9e193729acb38bc6648c01269633c46ac9359027a3f8c7e093e310ea3ba498b8f4515a21eac7ba8f171a2a3ecc37493d31ac94c5e40f8ba921714d3e664934b19e2403c769900d19c233749058d5926b24d3c8aa8fe3103e018c8dc90e11f8217048f580a91fbe08e45f285ef0d0241e483f8eb11d663b7c6218e491bd64c5c727536599c64f449b58c01273a2db49a58cf1201a4ecc9b28fab19164b8476d8edf276a207c58c8f6d269633c476f93b5152e338c6548cad1c5e1d9c2388ef11d3a357466f8ce119ba255c56887ab1fc230546098d5b253e41d478b90e11dd6148c7ab9293218a1d7c218939b05653f867d882390d023d527b6cecb1b5a488c5308ba921713eae9b28ce327a24dac3b384711de2318c6308fab19c64ecc9e8936b18024e748068f6d19464d947178ce327664ac49e8936b0ece11c47788e9d269633c45788fe126e62a5c56887ab1eaa1a0411c90e11f6247fc9418f57182a304c6ad887520ea3c5c77493629fc338bc600934b19e23b6c93d8d5926b23f8c7e093e30ea6034443a8e7723163c747748edf12ae2b443d5930f1eea3f840b58b1927c24e1c3af83c50a4618649484fe19e8a4dfc78b9387199a3454374837f1fc2434c8fa8d2f214a4f827b6cf6d1db64dcc99e881f1632481c8aa8dad244629845d490b89f574a5c71e90811f6218b479e91489edb40349058d5922aa04f44e58ba91f5d4d8e7249362a733345498a50a5967640b29b1c6e9199a3454869536599c64f449b5934b19e240349b28c8b25c23b6c76f93c327694d9667193d126d630049ce934b19e240349b28ce3276632446718e9d26c64dcc54b92a51e0242929b2d2e11d363b6c9038edf276a207c9c45363a7a24dac600934b19e23b6c6ac93631dbe4dfc9c3837f1fae4e229b1d36b027a207c82152b199c64ac45e19363192e3c047f190e104721a049b7936b14aa4ac45e18ce326c6325c7808fe321c208e4340936f26d640347aa8edb24164d9432791551aea32ac5d98e9d269633c48078ed31dbe4e642e08f4515ea445c8b291eb169242dc83e939f1e06367c6da8da7181e3e9c7588f6d1e2d4e6640f8c01273d4d969b192b11786338c64b8f011fc6438411c868126de4dac9d98a5527a949f66be8883221d4d8e9588bbd273a481c86e936b14aa2ef48068e5d1e2a3b6c9a58cf11dbe4ed440f8c01273d2f8609791e3210d4ac66718e9d269633c480693d126d64ac464b8c8b25c23b6c76f93b5152e29545df8f011fc6438411c86811ea93f262b08f64a563338c9e8936b14aa4ac299ecc9126794ac695890e10472)) (q (ReplayFast.packedGroup 6 0x3bc467193732766052c94b900d25c23b6c7aa8681047243847f18f0119ca335466d8ce119ba377c9ce900d27a2338c958937327662db416b8ecb25c23b6c9a58cf11dbe4ee49da4ddfa3fe31fc3b98d15203e0b4c43a8f611dd2434c46287b12442377c7464e55812e063c1d293aea54b35dc85b5373a56240349e892e11db64d2c6788edf276a2c6474d8ce3273a2db49b992a5192e09247658dad253248b46068f171caa3d52952d34b19e23b7c9da8b190ece11c4778939d252e481c952934b19e23b7c68e8d1f26f24e1a952cf011fc6438411c86811ea94a669a58cf1078a233c30c9298a6e740349e8939d16da338c74d9373240e09247658dad200e325c66c92b125c23b6c9a58cf11dbe4ed454b8b1902d61d9c2388ef11d3a2ffc811922d1c92148c30c8f5525221a0411c90e11fc63c049528e2f178e3b6c9a58cf11dbe4ee49da4bc7a3fe345480f88751dd240ac71f821924523b829b9d00d27a24b8476d934b19e23b7c9da8b19273a2db49b98bff19c6050c66c900d27a24b845e88edb269633c476f93b51632318c63089cb270e488c1e285230c32367c6d59291200e3b8410c92130fe23cdc8a48bc724f54dce7b58ecaa4f7347c9bc538f9fe64e3a9e8d2b10ece11c47788ce31d3a4e749a58cf1201a32446458ca319420d8c06993b327a22ffc6658edf24f63b6c9b9933d16322a5c903936d270a455434081231b5a08e491690e123fe392446785230c323f8c9488f011ab64a9478b8e2f203e34543a988751cee3ba49e7902b1eae10c4880527ba69633c49588ce306c6034c9d993d11dbe332c5ff8ca11946324474e900d24f6482c6ac935922aa4cf47f18dad1ed64e4458c892523623d149bf91eb0e564e4c7f18fc119c63a7480f87730ea6034473b8f1d279e4e9c7ba8be9261d4e4e78b93931c5e1ccc2de93e3256e4c3c16980af26d639e29c9c72b20fe2f947ef4e799ce240ca5f1c34917ed2fa618b853520fd4f469588ce306c64f445f48e2f095a18a4359934b19e24ac467180d327660d8c650900d24f6482c6ac9359261e455499e8f7517c6338c7b5892523d64dac73c4be39e2e3d1458c8f6aa56f1d9c2388d5d1eea3d5c95b53d1a01a4e746458edb267a481c8aa93b926e52fa69588c911d3a2fa476d9373152e2efc7808fe321c208e43408f5497d34d2c6788edf2562338c06993b306c63a746ac93591fc6438411c868117d24f449bf4be9a01a482c8aa8dad1ab249ec9e28be9245a48bc83f8bf10a5e2f8c08f872b11b23dc48f5875927263ab29e2c15f23621cac83f90550e161d647b853d199c63d5480683631db6482c8aa8b1901a63dac9d952b199c64e745b6900d1eb63b5c7868d6b1e8a11c458c8ef125624f449e292b11eb63c347a28b19200a338c9ce900d1916034c7d893211ca22ffc9bb922d240e4e5a7d8cce31f62332c0698ca119464f4471792b11eb63b5c6b584711de23c347a28b1902d609bc6ae900d1db6482c6ac91551ed63ea411c90e125060b4c73890251c5e3bc494180d11e3a47fc8708ce3274e3bac29a8f57015e3d72812cd3f0e6616f47ab8eeb015e4dac81953c5a5c23a6c7658edb1eaa1a0411c93c51eb63b6c7aa8681047243847178ed71ad611c47868f451632338c35986291a7e3d5c812814b264239446d68bff245940966318c6121d640949e753c5a3fe4f140a5936f26414f166718c7f1c5e3c347a28a9704de3b5c74e939d18c631846708cdd21d6481c8e98f4313ea407c71c8bfb1a3234fc72b8a19257a41d46ca93c4a79f337c67080af279d4e9e8078cdf19ba4dac81b8e3f0c3a4e9c7814fb199c6034c6508c8b27a238bc9588f5b1dae35ac2388ef11e1a3d1454b8b19200e3a749ce900d0d6618a44a384ad1a7e3ec47aa93210d02394411c907521c23bac7ab8be9266a481c8aa8dad245a301477087871cf13ec67ad93d119c61acc69f84ad128e18a40698e2f25623b5c6b584711de23c347a28a97163209bc74e8d5d201a3b6c9058d5922aa3ec467180d3194235747b58fa904723bac9b58e789f633d5c87082391f5239446d68fb0a66b40149bb4be9a01a482c6ac915517d236b49174fb1a0ea2fa49174e7999b2337c67080af0dd240cc73c90c6a6d7338c74e900f0f0e3c0c6bb90b6a7a34ac47ad8ed71ad611c47788f0d1e8a2c64671939d16da40349e8936b25623d6c67180d31f623b6c9908bff26693ec667180d327a24ac47ad8ed71ad611c47788f0d1e8a264c54b8b191f063a746ae900d241635648aa8f6b1f5208e487091ff1f62338c6508ca31bfe332c7ad8ed71ad611c47868e9d19be338473787731a2a0b4c3a988751cee4f5471d8317276e3d5a9eacee91e8a2a5c83c907f1886392472b8f0b21a6379c3d891aa9f6334fc7d88ce319463d6c7868f45152e3e0c74e8cdf19c2337405787a71e861d4c73b90c5218e38ec4c1907f0b9a394a7d8cc031f623d5a9b5d2e11d363b2c76d8f550d0208e487091ff26d6052c9b79320a6d7338c63f8f5b1e1a3d144c98a971dae35ac2388f831d3a4e7466f8c6318c2338466e90eb21de481c8e99025203e34fc6018fb11eae02bc3d390c713ea260c68c8d20a6df39449a4cbff1b5a48b280fcc7f19c233743b9901e9f630c5c406907f1f9617347ec53b7815e43129e8d2b11eb63c347a28a971632) (ReplayFast.packedGroup 6 0x412266ec75918622d7466e4c61862e418a66ecdbb225d42de85b8f8299c3048c72953d1a7a23ac293ecbb324f942de51e8abb2759403697380b924454e3e4c9816b1d9a0af491e5101a2023e0a917cc27026e3b32880c4990b4a4eb29d9cdb520f94e7691193b594c242e26aecbad056a41427add2231b22447a9e8cf7d1e05338e6008e9d827a42e29a5d34b19e23a7467193d1179e3d6c6ae8edb1dbe4ed4137939d276644046ba907d27a2357476d934b19e23b7c9da922f17863d6c9c78f1719c64e749d9900d1b2a4f045e791011b4e36d48038e9d04de35d485b8ee11be64e8c66a8a970ece11c47788ce119ba3d546b0868105520adc11c90e123fe3f8c7808ce51a3a347c7278f531ca6318c7a182d31d823d848ce933f244219cc7ef8e15215d318e71787a720fe22dc7ab500d9eaa1a0411c90e11fc63c0468e8d1f178d4e769a58cf127a2357476d8edf276a09bc74e939d1aea4bc29ced3d117863d6c6ae8edb179e4e748068f550d0208e48708fe31e02325c9d58ce302864f445e18f5b200e357476d934b19e23b7c9da8b19245e4e3c78b8d691b563b846658da3179e318c6308d61056e3a243f893a122914f0606c8c29225d4a767178f429abb3d6c91793d1179e2f0c6718e9d1aba4a749e08ec31aea4a649a4892523d64bc2739ce7320653d6e9e88e9d1eb63c347a2826f1ca235d483e8f5b245e34fc7868f831e8a2c6493d8c031ca24f748079321200e3a7413793d11aea42dc5de900d1cba338c0a58f151dc237cc5e78ed718c2318c8758f371ad611c47788f550d0208e48ff90e1199636d46d38d3d1ac20aa499f9351138a16f47754cdf8afe40ca807d3d1179e3d6c671922f1a7e3c347c18f45163249ec6018e5127ba3a741378d75216e332c76b8d6b08e23bc46ae900f19be338476d8f03253a32b4654814b1f5208e487091ff18fe3f6471787330b7a3d5c77590c50f0e39e27eccce31eb63b5c6b584711de249ec9178d3f1e1a3e0c7a28b19180639449ee8d5d02963ea411c91ff18fe43846548cad27a23f6454b8e9d19be338466e907f20aa38e406c8d511cae394c68c88b7048a3d5c3a987a726e939e673c81a49fb317342168fd8a7bb36b49ee4e51a45e3d6c69f8c031e1a3d1458c8f8327a22f3c67193c122023b6c9908e511ad24f1c9158d951b26048c8878e5317ea4af46a8527b9eb63c347a293d124f635d49d1527ba4f63b6c7ad8f0d1e8a2c649178d3f27a22f3c671910126424e8c6c98d68a4f73d6c7868f4527a22f3c67193c11aea4e8a917d3d1177a2f0c6718e9d269633c48068e5d1aba48bc803927b1aea4f3c76f93b504de42dc9e48fc7279e4d2c6788edf276a09bc9e8927b1aea3a746d68fac9f8f4ecc7618f151dc237546f98fc71caa36d483e4fc799b61d9c2388ef119b2338466e8fc71fc63c046728f3d23fe31fc3b98d15203e3a3443a8e750b8a48827e3d0e11f8d4f269e8927b1aea4f3c9a58cf11dbe4e8c9da53cfa7a249ec6ba922f19c62f3c5e18e9d269633c46ae8edb253a3b0c9e793d1178648bc5e78edb253a49ec6ae8ce31d8635d474e826f25e14f3e76f937f269224948f592f0a4f74f445e1922f200e2f3c671934b19e24f048808edb27663b7c9da8b1924f64f3c9e8922f179e338c9e08edb22024ecc9a58cf11dbe49ec9da8b192746364c5ff922ca79f2ffc9168da31b563b843b384711de24e748068f551ac21a0415b823921c247fc7f1901f1e020b4c64b8ec11f764eaa93dcbc31eaa1a0411c90e11fc63c0468e927aa45f4f445e78ce31d3a318c6308f5b1dae3c346b58f4508e209bc778922f1aea4e8c9e78f550d0208e48ff901f05a632740a592f126414f3e7ad8f0d1e8a4f449178d7527463a7413790b71dae35ac2388ef11632338c66c8bcf201e3b4c6ae8edb1e064a740a593cf19c64f445e78edb253a052c74e8f5b1e1a3d14137922f1aea42dc8078f0327463b5c6b584711de233646ae8e491ca23ea411c91ff0ee6345480f88751dd240ac10c93c8a79f4d247d48f5f047247fc80f82d31d8241f46cf8db51b4e34f49898eb0a45f3d6c76b8d6b08e23bc47868f45152e2c647c193d1179e338c74e93c11db63d54340823921c244049908e51278e415483a8e2f0bba3d5c91791ff279e3d4480f522f96324e8c6cd8d93245a48bc5f88c5726663f62880d39d201a052c16b93aaa7a340349e892e11db644046ef92b126e64ecc74e900d27a24b8476d934b19e23b7c9da826f273a3a6c671814b240e2db416b8ecb254a1d9c2388ef1252e401c7708df319aa264c54b8ce119ba43847f18f0119ca347468f8ff31e2e4cf46ef934b19e240349e892e11db64ac43b384711de2338c9b993b302964a5c7f18f011fe63c5c68f8d1d1d3a3b7c9da826f273a3a6c9038b6d05ae3b2c95290071dc237cc66a8993152e1acc7d1930f0f0e4e0c23c8f57180640229c1d383138a4f2c9dc533da3fe31fc99e8c031c5e1e9c8048f56a67b3d0c1698e711d822f1c99e930f0f0e4db2880c2390d023d529c2cdbb21554db68198615242d4cf62de907f17ca3f7a5e3c5cd085a4dea9dcd07f20aa1c2c3ac937aa0130c5c406907f1f9640226efce9d201a4f449708edb269633c476f93b504de4e7467192b126e64ecc5b682d71d9635dc83e8db51caa4f44958876708e2))))) (q (q (q (ReplayFast.packedGroup 6 0x3b246f583bb0552458c66490a5288236c46109228a8834fac94087f107fa450473d91431cd651047c383bb1c4a3cf477a936328623f7c70a8987215e4fec7e684af1c563e8468b8244a8831f94987543f9f1e3a5476954398d6e31fc665857f0d1640cc00981ff1cfa50e475a543d983e48a2a1dd07d21822a845db54398372009c6795437822a4892a1ad1af14ca41f2976d30f260616749769280a85b1fdca1682449a5f255c82852f998023df49138bb710be4be433e509b9cd637ac8518ddd1c1e3c148a88f87233a02cc1f78849213634bc91054339b6248a44e18fb4a83f38bc2dc941ea86338947808e3703f6397c8518ee31bba3c844f48f04a85f3e1c1dd8e251aee3cf47808ef526c63ed48608e37154238547e693ef215e377425790a31f42397c68b83f30fee0914987942d8b7238aaa15cda70bde4302a14cba91f5e3e3c74a8ed29f5f04f44e58faea84f36c47be85ef235e29948605425a8423f32a11c9b10bde4d0aa10c57f11ea40cc5d08012a68336b47b593411f69507e8318f74a68736b49a19222a8174d0497853e9a7d25044a0b940b1e7e4ae4a0383631d0150766d58bfd1efa3fa4938541b9c9e008c7d3541994060c347e754179e7e5016a029152a8174fa4a0893e91e7e502c3ab92b8a82b1e0c1dd940f23c243a2a09cbab1802255c8285411977a3cfc9fe540f8f064fbaa06cd7f27e1502ea058f3f1faa4d8c7578ef5281a2ea4a078cc727d64fdc28b8f8f1d2a3b4aa07d2b9190237345d48d83173e429498781811e7a3c046db8b9d18023bd4a0785171f1e3a54769540fa7ee503c9f5879f10262d247eb8df90d6e45dc8bc91b127fe3dec9f987f107fa3cdc76491411cf6253c3c1909f194635c459d8d7f1f9a458c712910b027a4fec7ba8e2b010609147a18bfb1c5e46dc1a49038a81f2ea46718f8f1d2a3b4aa06cd45280e40a292ccd8724b12fa668a8be8a7f704d41579190a5734ae49eb540ba8163cfc79e9363214a3c047ea8f3f27f62ea49fb851727f94fee9f58a350d6e331c7448f37198e1adc6fc8f3f1e7a3abc77a894f058e0c244ee90eb146a3a246ff8c811baa1fc44ab8e7d1b9a2ea46008e19194641444098063236247b49f98ec927f617143d0914b1a3243fa9fdc783215e1e0c51a8e8907fa46147918e7d0fe237544ab93fb077e452c68b8d19229e2b4c87f540b9e7e3abc77a8d45280e40a2a04cea127ad501e72e9405a5724822a01ccc7280328d435b8e88a7ff28d474453fd9d423e3a9f5ce951aad4f9e1f99102a7f7427c71490e927f6427c8748e371c4e2b7c05d90671e4238941f98e5f2152351c8a753fb9a162b6c91f53e99e7e4fa49fd8e951da64f9c32793eaa7f7322c9eb92a91da54fe6388924ea7e30fcc8b152ef9a2a0ecc8154fe192023f829f5cf3f175642947ea848f27d63f542478bab27ee3f5479f8e951da63abc977902924123972977ce951aae331c2478c011dea35142ca84a70d6e28d49778e970fe20ff47c393f127e63b241d88df9215e342c60d914ea7d74c3c79f93f71d2a355c6638b2b1da63abc77a92091cba40a46a284a70d6e4bbc1a793eaa7ef30049758a61017242e49848feb00c54fd60d98f48a7e7368c93853f1975630041bf8fd712ae41429f7c3bb1e094fb65d4911ea5d72ea46d58c0124460dfc8fa8fd725d54fae5958cc71d121fc460d914ea7d33cfc6b38e951da609249f3d20922a54f961a79190a7b7345481553d7a412355280dd223272b1fd491253bb9996367c6d58e851e0540a65cf8ea49acf3cfc7408e5d1d2a3b4c9044e81973e317a852cea125414d8e3b384711de23f048ff8fe31e7a3c049508ed31e7e3a52954cf3f1d294a269448b6d17922f0c954539b9c324d2a7f0c33f20813db642f9040a587003c9614fab9eae437e4809040a7a717248204d6591ee4f7e6179254a62f30c426f8492a7870da4887519f9cd63b8a9a9cbeb02d6447c1159226a7c3376c7824fb3a3e242aa9cfc94324252fe661792c4a76f12ec53293e3236a41829eac7591b762d748b34c4f9f8a313c7554e6f959a411a99acbfd26df1d047e94f5d9b72447a812cdb1181212fc91452839b62489a9cbc0c5106a056483153779b66218c9144fb1a2f23004406933d1f9622dc7b85005812a41f29b5cab920f94ade6b99114a7c717342168f7097d3059c30e902aa74f17342359060a7271c74531907ea6b346d44094d599f2240aa9b6cc1318320a529dccd911b1e447a9decf45277a395a804cd91024604b47f68c471ee14e0e8308bf520914cf6480880d20714a96747902aa62733347698d9f1b5e368c6d58fa71d624c4c781537397662ffc916922b1b2a364c0918ff922223dc4958cc31226d3d464098b4923623d448b24ddf9c6e3b8a62bd1b122253d466c9922ca58f1b745d98d951b264b1c8894e8d9b5a488a80fcabb147a3dfa7d6cabb147a4dea7e3ce65242d4f2618b880d018a40e26a0c5c1042a257c6a0533398624cca9e7c21512be3dc27adcdb7103e2c648248a6111de3d6a9e3cc3125694a3e7c183c50c324a3a9bacf83031e025c9d64d519f061c7c34d93ac9cf322dc7294fd9916e41fa876cef121da4382972d2e51e854d4671c90529ad71964846500f9a264f76704925aa4f738c48f7d1ef0add39464d49202a53336f492a4ec39202) (q (ReplayFast.packedGroup 6 0x1714a2a90fca6fb37cc6649221194639249be8c81191e2ea46008fd71ae6414471287ab28a650b29bec33520a61eac568937d1ec551967758c011752304c60a8ab928b149d69938c95192640a46a2945b1dd62ea46098c1515725162a19c76708e23bc477b868127d243847f194331e0211c47788ef70d023d5476d92a11e06386493a54639f5236dc6d68bff28c6324464b8d551eaa3b6c9708f151d022ea47d754639e022f247aa8edb24f23a043478ba928ba41f48608aa128c242e453088ef1d1a0dfc6b98c2517ed51865ff879f102645cc8d89271176d517e5ff939d903e2c649ce545d97fe299436091b11fae4e727c6c59d1f1a3d3494d545b8d6e129c6008cc91fc63f94871859d28820ff465393fb27ca3d5c48090b9103e4abc7bb545992ae414483c9457a37202a2a2acd1921e14df69be8f56a8a734547b152379be633246bb8e171fc61d9c2388f011922325c64c8c9b19ca33a472d8d551da63d5476d92e11e2a3a04814936b1752183c6a28b4900c6458c35b91eb1c4a50ac7588eb326ca39f480e8f3b25025104633930f27de4fc46ee8ddb2152409a93cd2791cb94be6058933ca5ff38dc735914321c23f8c23892031e422574813860b1dcd49d66d88bfd186e2f2493a8c8b25c23a045d492ff175236c45fe8d771b062e6c860907d15424be45098165235e45bc8b9917b22c6204c5db90b914e629844779236a4eb36c45fe8c37179211c47789297191a49d45d492ff175236c45fe8d771b062e6c860907d15424be45098165235e45bc8b9917b22c6204c5db90b914e6298447792369b1336c45fe8d771b062e7c5cd826f02d6430483e92291efa2a845db8a271052499ca1e8c2122d62fcc88152ff94ca1b048d792fea46f025461292371fda36246a75433999235dc70b90e11fc611c47788c91192e326464d8ce719d2396c6aa8ed31eaa3b6c7818f1525c22ff46d890291d0235149b58ba90c1e204c5a48063284e46bc8b191eb1d623acca198fb5218237ac7758e37154238549b292031e324acaa28d0a51e023a8472d544fa3d64bc2a26c28d11be31fc6658e851cfa004c4ea9033070642f29b2c9d5170e4d929aec73326b950fe0dc914ea6d730045d4813d0c1e42e274ecc0117523a729f4d3e926d650faa12cab11aea2ae49784fc798fe15fc3c38fc7206540365ff8dad2686430405c8a65235e489aa21cdc9250151066f99440a6d74d8c79f8e951da6482472e8eaf20524dac74094111dea35142538baf1aea2f0c79e944302963f54558900d17fe0a3435b8c7f199615fc81980131cfa3a146f68ec908764d0c70a8b85284940369878ab925e21b043f28d72a8873cfc74a8ed324123974757902926d63a04a088ef51a8a129c6ba8bc326c6355c5fe8db128863cfc74a8ed324123974757902926d63a040a59410a8873f54558941d1d9211441dd9443261e2ae49788a65235e46c4806544b97fa05942bd900ca89349748b5544398fe332c2bf868b20661fa45c7918727ca4fec73d8e2b1782345c8a74bc1975e27d43258e251c724ada9f2cb5327c95116430907ca6d73cfca088ef51a8a3a5479e942f1aae4dac6d68da71faa3b2422886b7198e300438b84a7175e2f0c780944508a2129c5e18f011aea2ebc5a491630e2e45945e0879f22ee3dec35b8cc717860364a2189010fca4bb2a21c79f0fca45e435b8cc725da2b44a215445a1724144480895725d94dae79f8e951dea50bc6ab8c010e2e2ebc6c18b9b1a8a504479e8bc31e0235d4608936b094e329ca22536b9faa511c85c8a6111de3a341bf8bf7184a35caa21cf71116e510aa23c813283e46c49f954458d6e331c6008717175e2f0ca22890125da511c6ba936b00c5511e4ab9050a88b1adc6638c010e2e2ebc6ba8bc1178642e43cf8b4900c645dc8bc916523d63dec83e80d901922ae411e8f7128864bb29b5d1eb26d5510e0ac9038a85f300438b8baf1b0635d4608942f1efa05948d79163102642e44778c251fd950be6d88c010e2e2ebc5cd8d75177a507c85c885f244e284c8d7917314ca50eaa0fcd75177a1e7c031917323d650eaa1fcf3f287d3f363d58f16a88351049405431a42e51061ae9210a8533a3c90852479abe3c140609246a87f50fc6458d5524124aa4769543fa7d23abc77a92b9280e40a46a2943f28523bd47579407205235146bb936325723204a208ef51d5e501c8148d4525724294a18868b261e3f345ff8dad1ed60dfc8fa874124513f367c78e951da550c69b18c81214a3cf470c941d1d920eeca188bff1b5a237c6658d771ed6272c9a0837f26862a848fa8e151f9a48a4a108741261d50c67c78e951da551069f58e191946510414686b717fe237c6658f3d214a3c0477a936313964d04a11934315423b2470a8fcd1bda5084742930f0fe20ff446391411cf6464472f8adf097a38ac7d08d1700f60912a20cf8f1d2a3b4aa14cfd501a64ae2a1fce81287e50a47ea8ba9180235dc9b18c81214a183c67188131692018c8d7916323d6328c64f9441286231aca148fd51aee183c5d48ce300c647aca158ec91bd60aa45a491631c4a204c8d7879f22f245d409e8c0117363cf48528f0126c638a42ce93eb1b62489c9148fb521820af471f8e3715422f9491a941f211a0dd448e8e6b1cf64504a1754318fca4c3aa20cd772856) (ReplayFast.packedGroup 6 0x4df67a38d6ea8cb3cdc4a7909ea7df3c8485054219c6e3f8c23883c10c2e480c813900d964e4a766e7909ea8973d5476d8bc0a89b3c0c66391bb8d6e485aa11cf631eae1e7c8bc933c97831d5c32793269e9f3bdca2f8fa90c9e1d5c94b4f199e324fc677b8680a8c738643b3936327d243847f1945128c64fc45e18f011e9e326c64c8bbd08e23bc477b86811eaa3b6c64b8f151cba40a46a288df1cb63b4c68f8d1d19d6339463f8ccb17824c3c71e94231b3e36b46d88da71f523c0c7588eb30d6e0a347428eb707fa3b0473e8af700262e1c81992211c5e1e9c72490591eae461470a89e91fbe480c8dd89a9015241faa11cbaf1aee41f436087e51ae54d0678e8f431d6a29147c654399cba472c5e18bbd1eaa3c0476d8c971e2946167c390af0682461291fcbfd24514dde5fe9376a30b46147c39191215e342c91f4bc191be2ebc63f8ccb1aee15fc34590330fd22e3c73d8bc11e86345c712929b22c64f944308e151fbd3d3e64d8c99177a11c47788ef70d023d5476d8c971e2a39748148d4519d633a46738ce515723d3a9f8c76708e23bc477b868127d243847f191cb1c324d8ca318ccb0ece11c47788ef70d0235dc9f490e11fc651447f290e327e23ea46d68bff28724d045ff8dad1b6e35dc6c18b9f1c2e324464b8c991936396c6aa90291da63d546a28edb1e2a3dac4e5837f0af62494a1191f524da3ac48b5943d28994d0678092a11eaa3b4c76d8cf511be2ae4978927504de2994781927723620a34938922d1d6237b47428e7d00263a0c8fe88cf1ec550e63b384711de23bdc9f490e11fc651449f88fa917fe36b46db94630d0235dc6c18b9f26c63baca1c8c91192e326464d8ce519ce33a46758d5520523d546a28edb1e9e4d0478a54399e024a847aa8ed31db633d4a1c8f03283a512c94e868b11be31fc665941d201a3ac470a8aa107765084901529da4ba4bc48b5929d14c948163458c7f13d250827a3c5c1186e30d47a38d1b24094ea668b914ea3973c647808bc91eaa3b6c93c4f1999223b74970544d9e0637b4a26529da35e50f2a1cc8df28714fc6a31876708e23bc49f8814b01a64a5a9f8d36328c631fc665876708e23bc477b86811aee4fa48708fe31e02324464b8c99193633946738ceb1a3a347c72d8d5520523b4c7aa8d451db6237c78a93f1193632648148d4511be11c47788ef70d023d5472d8d1f1a3a33ac6748ce719ca336c63f8ccb1aee43847f18e371e9e109c4639203204e4a74a138f031baa37cc35b828d242e3c6475b87f107fa004c5c38915039639ac8e58f0720663b8c25e8ab3213243c429b85c527514fc69f888df1eaa3b4c63f8ccb1fc611c4345857f20661fa45c780131cee39ec73e864b1a2e4a6c5a9834f27ca4a048628e151e063d5c7ef8bfd1b62509c0628a6523d63ac48d789e9244e480c05c911ca7e34c3c9f88d7717fa36c47da8a65235e1d0491453f19e0637cc35b828d242e3adc3f883fd1d8239f40e58f8715ee004c5c390331c5e1e9c7ab80c527e203144c3808305023f7c25d9179208e06c483153f1a4064fc45d293ef1c423acc2f7942b09760c5c82353ef818a3e1c910905927de12ec36091f720ce389c8c88e1513d23ac446e8317208d4fc67358e5b1da6347c68e8ce919ca35dc9f88eb328561b043f28d72a7e3488482c8d7727de1b044308d7327e238948138a411dc549d66bb8bfd1b6241f453291af0e8248a267ad237264e32546498cf4a46f323c6468cf5a05235128e7c6b728814fbea158fdf1d6238541a090aea23b020c88e529d91be396c7698d1f1a3a33a46738ccb1d623acc1dd8deb13d251748e584c90fc21c8c2b190af1f32488484e834118d63adc82c51cb99d23394735914f00f63b8aa2ec9e9097a12bc84e90af23c212727a7ce3711be31fc66590e11fc611c47788eeb0d1615fc8198f4f0fd22e3c009895d1e0e39ec78e92030c9623d468b9099211e33fc94d54638ece11c47788ef70d0235dc5cd93e921c23f8ca28936328c62f0c5de8baf1eaa3c0476d8c971932326c6728ce719d233ac78a8e5d1d0240a438b8c011a8a51743b384711de23bdc34094631eaa4fa48708fe317863c0472d8bbd1db6325c78a8e5d1d0250bc7818cc7193632648148d450d6e1c5c7698d1f19d633a46738ce5175e2f3c6bb8b9b1c2e4d8c6f991cb1be6331c35b8d771c2e51043f883fd1cfa39ec78393651d66369c94e86c120fa430471b8e1515424acc90151cba61e2ae4a19907d1fbe369c70a8eb11d664d9473e901d1e76472c75493ef215e37746ed8cff239e33d45b090a92482409c71a93f1246d51767d48dad288e517485c907d218229844808e371c2a2a847468f5724060dfc56f909d253a474c04c523790522edaa19c6c11fae504a78cce7d1e324a046358c6721394a766008fd71ae64144712929ca8c71d9c2388ef11dee1a046bb8d8317364fa48708fe328a2518c3b384711de23bdc34093e921c24d8ca19923717923d5476d92791d0238645d48c0108e23bc477b86811eaa3b6c87092751de243846478c8d20523514a3286b7175230046648d770b3a51043f883fd1d8239f48a08e7b09ca4df440f826f2206414485c8e251c5e24047ab813527f6424470a8e371fbd4df67f18fe521c647f45c38c81182630545e98dd51992336c93b937d0b62))) (q (q (ReplayFast.packedGroup 6 0x3e1c009894f27e640cc7588e2f0f064644713942120ce38941f98245204e345c6e790a9229e3774a4a4c63993632647f18681287240a46a28f5528a20b5c7d48e191fc63f9468e8d1f1efe20e446f8eb721c647f47b18c031ade31fc6658b9f173a396c5e9876708e2318c6db8fe31fca347468f8f7f1d6e438c8fe8f63180631fc6658b9f173a2f4c6758ce51b563f4c6d58c0317a6233c9168f95291d3f4e8198b8f1cf63d0c3258e2517f6152c7e9922914264f3c5eb4c639e061adc7448fc71cfa3cdc6314f4fa436326c64c93e921c23f8c6488c970ece11c47788ef70d0250e48148d451eaa3b6c72d8ceb19ca518ca2893631d022ea47a793e921c23f8c3b384711de2486c6488c971dee1a04a1c8e81193632648148d451eaa3b6c6758ce528c64d8c6648e51146a1adc74487f11cf651d470c9488a8eb43847f194391c323f8c7f290e323fa347468f8f7f1992326c64c90291a8a28d435b8e891d8213941fe8e770fe22ea46008bd319d6339c3b3847128ea4c3ca258fe31fca347468f8f7f1dbe438c8fe8cc9146a1adc7448f37129e3b041b08ba9173e2e745e9876708e21e7c5a48063237250348f680a9204e50843f2895722c641a46bd8e3f22d23ddca3e8137270238bc6e78e7d170e3b0457b8cc91cb63b4c68f8d1d19d233947f1876708e23ac475994231f32488471b81550326392482c920320fe0ecc4d48f56a70352047b1544ba17241447f08e111c5e0edc7ab94831ec5394690d8e5b1da6347c68e8c9b19324fa48708fe328c61d9c2388ef11dee1a04a1c8f5520523a0476d8f031a8a39447bf816b1efa3ac43c183bb1c32207c5d48c01192e32448708ef11d3a42e48288f151c5e512c6aa4e51a4364fa43b384711de23bdc340946326c638647284f4f9f5252349fb8f4f1e0652246638a350d6e4e047444f4f9fc63f9487191fd1a3a347c7bf8e811752300464d8c99205235147aa8e5b1da62f4c64b8c910ece11c49fb8f03198e28d435b8e890fe23b0473e8f3709ca0d844ea894f28ea4c3c7a78813169246c4a0693f3204e3ac46e787832916427a7a7d0b920a23f847a78a611c5e0edc7ab857b24563d8c7249398a92b342c859549385220c747624c63a61e004c4a790330b7a233ca1087a71eae2034a48837700721cac7bd93c920aa318c88480d91e4d52468da922ea91f1d9c2388e2f0f4e15fc7ab930f101a12fc755548d8a2e123c762548b8d4a4202a44c81f1752300474e90511e2a38bc6aa8f431af6521e7129102a90b22f441e9168a9071ba47ed54819a2a51fe2739034a8fb373c09e88dd25ca427c0c9920303e6143482352e59c2a2c9c823850d240551d668e8d1f1efe39ec5d48c9b193240a46a28b9f173a2f4c6758ce50ece11c4a3a8f431f1a38941868e37204e37146bf91631ae644145a486fb1d3a3d941b4917c9fc330047f04fab980238bc2dc8faa9ca343847f18c9b193250e48148d45175230045cf8b9d17a633ac6738ce521c21d9c2388ef11ca22ea46008bd328f642e47a7885f02ca1d0491e4e519dd651d47288da51efa4bf4a3b8a131d3a42e48be8e11120235ec7ab9163026a38949724e519cb63b4c75883bb0f063acc5d48c010ece11c40c0947528f242e40c083bb0f062ea46008cc919d633947f18471169246e405494771b26458c7128f4305a61d4c7b0919d1dca4fec910940f1eae39246ed8ad1213e38dc59d8e5120fd512e6bd944b1dd60604a3c547b969251dc6c987e522c551e66758ce71c2224047ab8135235206948625477902646bc5a48d83244e48a41158c1d184246dc6cb9162a8eb2ea46008b9d17a63f8c7f290e30ece11c471781670b7241447ab879f102645dc8da91fd1ef63ec47b15473917a3d1e41e8ec4a8c71d9c2388ef128c6486c77b8c91192e3d1a9c1cc011c5e059c2dc8f171eae24044069382a8e33ac47599247a3023e1c923546f8212023496c546da40e2ac474d4d599ab24882a35cd1922954dc60699370a8d336d4a26d07d154243027a3c6811dba4b32a25cba91802207c0b5910320a242e410b885f24793d3e5d48b9f173a338ca099168a5fb30040b28b4925f9508e3f883fd1cd63e1c8508ddd281d486e9f490e11fc61d9c2388ef11dee1a04a1c946328a24d8c78084711de23bdc3408f551db64aac90d84711de23bdc3408f551db633d495590e128463d3c2388ef11dee1a047aa8edb255638642388ef11dee1a045d4944b1f523d5495093f71e0637e46638a350d6e485c79b894f28413d3e5d48c01182630542388ef11dee1a04a258fa90b3e5162a11c4711de23bdc3408f551db64aac8708eeb1c32508c71b8a030ebe409c7a78d7f1752304c60b8d9520e61bec0fd8d729e9f2ea47788fe31fca438c7a791fd1afe2ea46098c171ade3d1c6df90730df607ec6b954239de23bdc3408f551db633d40c08ba918024a84a11881f1e9e414485c8d9f1b2638bc48091031eae389409a909109ca3b045e08fa91b565132a11cfe31fca49dc3408f551db633d40c08ba918024a8460c8c1521c647f45e08fa927ee3c0c6fc8cc70d6e485c3f88ec109ca3e3471781670b72508c828521ba8aa3a029cac43b272a49c284bd18b1e0e2c9c47a909d27f6425c6568d352435519e6ed909ea8a750743fa8fe997fa10ec7be8fe9244951561b18249264d) (ReplayFast.packedGroup 6 0x1adc6638df91d1253041fe89dd1cee511c5a490df20a242e47ab8e2f1c224d0aa53d4112949377e7249054a68704d48625447a972458c8138e2514063b8aa5ecd7b17662f0c5a494bd0dba4592a6fcfe30ece11c47788ef70d0250e47408c011eaa3b6c6bd93e917662f3c5e192cd0e2e537c9f48bbd1fc61d9c2388ef11dee1a04a1c8e811eaa3b6c5e792cd18021c5c5e18f01193632648148d451f1e533478186b719d633a46738ce528a23b4c6bd8b9b17661674a238cc70d6e1d9c2388ef11dee1a047aa8edb259a4fa46f9941f239e53047598521118a0ff44ee8da71cee4d0c5a480632972458c8f590271c4a377c83e5343a1be535c7ab54479f5236b4a239051217238bc53094791c2a4d0aa6fd30f1abb17cc6ae91f300c5535e09a900aa83f37cca208e7d26c94ade6bd8bb3256e41445a4916311824592a0acdef282953366008d7b1b062ecc60887171b6253346d88b9b1026507c8d78f7ca99b42e442f88ef244e526ea4d94dda2c6059295bcd7b1766082c5c092b6a94b52948708fe30ece11c47788ef70d0250e474094dd27d22ec460094cd056a536c5a494d2a99b30045e4876708e23bc477b86811eaa3b6c78a9297299a454c9f4941929ad5376a5290e11fc61d9c2388ef11dee1a049f48f01192235547aa8edb1e2a53748708fe30ece11c47788ef70d0250e474093e9176230047e190e11fc61d9c2388ef11dee1a04a1c8e811e023d5464d8c992052351472d8ed319d233949f48bb128a21e7c4098b49236252e481394df169252e440991af18021a04a538f7d1f523ac49b79404a9bf3c0ca6f8fe31e02326c3b384711de23bdc3409439193240a46a28e8127d2532445e8ccf146a37e46e78fe31cb63b4c6748ce50ece3c7c35b93ff0fe20ff479b913f1cd63e1c4a7947d1d623acc3c18f051bba306ca5954df9f5252ac6c9840f22c553768708fe31e0232446aa86811eaa3b6c78a92cd21c23f8c34094391d0235dc5d8936b1692103c8b154db8be630646098bb122b63c7c51c54d9a3f20dfaa6bcbb129a553565d891f3166230bc42054d39c3229548285419a1c23f8c3b384711de23bdc3409439246e3bac7aa92a127d251444098b492362506478194d31f5252e46fc8ef11dd606046008dcd25423b4c8709027140638649f98eb10f0606ac84f894f1e6e331c74454d38ece11c47788ef70d023d5476d8bc0a8332d248ad8813235e06046008dcd0d023d5476d92a11da630646098bb11efa52e475890271bde1e0c501909f129e3c445e08fa91b5648a471f8c2f081e21042d08e2f283153369f494cd1c324fa45d88c0114aa4142a68d3f32875533e7be943aa99b35dc5d88b49081e458aa65c3c50c323dc2801d203164e4acaa64cccf146a37e46e78e5b1da61d9c50194c1129e427c70c878328fa3ac2a02c7831bea43848138dcf1de23bac0c08a03213e06641d68e6b23c242846ee8eb3281d529677a8eaf294a40a4a028f3f1e7a3a046a293e9296a3f548528f01296e4fac6fc8a350d6e331c90b8f37129e52ec98794c90be62ec44098b492362458c6c994ab20055326a568f8f1d2a3b4aa63c4e5211e3d34a62c02721ed530e52a9048a9833cdc7d28ea9004e4772a5fccc70d6e4ffc76084e507fa1fc42dc93fb00523e32a5ec79f102646c48118f70a6df17cc5d88c2f26dd2f9e5f393fca977300495c8dcd297652b47c78e951da552ee7148813169246c4a5c8d71213e38643c193f31d9152e65d8800f1afe458aa5bd4a71f1e3a5476950df9802049c86f54b58eae4ae2a59ce07215152c66db8bb11b0630ac4678fed0af648aaa57c7f128d65282a56c5171d3952ae60089cb2953145c91154a79b5630044e5851724463e5c74e54a59e7e501aa02cf3f280a525c74094a51da63cfc74a54a5a7d252647c754a38be635caa50ce7d21fd527e85190a90d3e3c82a4ecf3f1d29526e600905121720fa442f91211fd6489aa4ccbb11aee4dac5a4840f22c5525e79f9406a91747cc8905475903e2ecca3a5381a48242baa25c81f1af62ecc38b8c01220651d6887898120a139465d682b517b93fa6618911e9e9f3ba481a521ba1722f9c911536380464dea644c517268946265c78e6b0fd246248548c892145518e6f98ea8a7d34fa48708fe328c651449b1876708e23bc490d8c91192e326464d8e5b1da63bdc34094391eaa40a476d8d451e9e367c6fc8df51bde3c0c7d48eb108764bac7408fe902d63df27f4c83911be3adc5e98d1f1a3a43847f18fe521c63dfc8fe8f631efa3fa49e78a129f2b300c7bf8993178e16f47ca53d39802417c7558bf527a53f4e7e990d297af30047bf89930f562f1c7cacc2720bd52566d29494a91f0d8c1249296a67b38bc0b385b91e2e4cf47ab4fb98d5a3ee27d6cc37186a3eb27e9cf9124414baea4692eaa92b29cc7e84c63998e326c64c90291a8a1adc7448e7d170e3b0457b836109ca0ff43f88e7b19d633947a18f8d148a046448b875f18c6347c68e8521064a488482c8d152069318e01491909e9f486c64d8c9927d243847f1876708e23bc477b8681287240a46a28f551cb63b4c5e98ceb19d23394a31945126c63d3c6658c7f1072237c631816b163203cc16b8fa917fe52545ff8dab25ce02e470c9222a92b3c0c35b8e891f8e1fc41fe8e7d1e6e38649878e7b1cd6)) (q (ReplayFast.packedGroup 6 0xdfc8fd94b11ec61a047aa937d0ece11c47788ef71fc6514416b8fa91c324e1c1bf91fb1fca438c8fe8edf17fe4fa46f48f6325ee2d4c7bb537da5ee1adc7814f39a61e12b49b793c51e061adc6fc8f391f754906a5294eb11be3864a7090e11fc651447f290e30ece11c47788ef70d024fa45d89241186a30dc9509277252e4dc494a8f5523fa31f46518fa91aee35bc6d68f2726fa3c0c14686b729b23bac55c84ad29b65112920d4a529d6237c6658e1929c243847f194511fca438c3b384711de23bdc34093e91e02324468e8e5b1aaa3dfc7aa8edb1e2a4b346bb924121c23f8c7808fe521c647f43b384711de23bdc3408f551cb63b4c68e8f7f11be332c70c93e92566300c5fe8f631e060a3435b8df3250239f40098b8729ee40cc6598cc329e94ace8708fe31e021d9c2388ef11dee1a047aa8e5b1da634747bf8ce919ce237c6658e1927d24acc8708fe31e02336c7f290e323fa3d5472d8ed31a3a3dfc6748ce7199638645d8876708e238bc44c94ef1e061adc6f992811cfa2e1ca738d8f1b4e3acc9108e49276e13bc7178bb11b0613cc23c918d1ec63d5c5f68c2b101a3fb455a9060a76f4c3c2f98ab9276d539e665889921c23f8c7808f551cb61d9c70c8ce719d23f9468e8f7f1da6438c8fe94ef1e061adc94083fd11be539a959d2b31e060a3435b92811cfa004c8198cb3198653d2920cfa91b6e36b45ff8f6b06fe5124781828d0d6e528c77592411d6a39f44ea90bd07ea3dac49291eb02be272c6d68fe31fca438c3b394e924823ad41fe8ec129e2411ca634f399e725082a58cbff18561acca58834920c144b689690038eb24ac297bc4f30ece11c47788ef71fc6514416b8fa91c324e1c8d8872b291e3c046758ce71072237c9f492f709e61d9c2388ef11dee3f8ca2882d71f5238649c3837f02be272ca478f011a3a33a46738ce517fe36dc36b883911be332c9f48e37200639c47729033198653e470c8fe327d22ec46c1876718363e8461793e517ee23bc97254f9848e11240a994f9240629748138dcf2142378c706930121964c547ab50039c6e13cc36b82d71072237c6658fe308e2150c42490031c6e3f8c23887e9002607fc84b920314ba409c6e78c1b214233cc6f18de71bca3774433834f2391400e8198cc320062bdc1b085431b9e306c85090f71c1a139c86590d2a007409c52e9002a5ef4f1431489471eae4bdc09a9203218a0694a7ccb2711ea46a2a6ccccb29b24b6e81994c5802639c473e8eb503725312a6cce2f09e63d8c61588cf26da53649a4537d97fe36b46db8d7721c23f8c9508ed324ee237c2388ef124ea53cca24941d20fa4304a268eeb26923ac404a8e1524061a2c72488cf07764df447a8f63201e439aa51cd771762528a920cedf03723dda823cfe308e204d447a8f5724060314823544986fe47d47be9448a9ef35dc6658bb11c5e13cc98785f315724edc6b98e490d824884a158eb2a9eb1adc9408e7d1be635dc8708fe31e023f9487191fd1cb63b4c6748ce527d22ec4a7a86b7250239f45c383fd231e3e1c76c87f11cd63b046f98d7721c23f8c3b384711de23bdc34093e9176253b4a7b8da71d623acc9108699248237746ed94f11fbe1b046b98e2521524b6aa7bcd77176241f4360840f1ae553d698785f3157212b488293b71c924f8c7cd8f62a9e338544c394f0a9db38dc5ac94c711ea480a959cd7711be43847f184711de236c493a94271dd63ac434583bb29e64304a26907d1c2a480c95988f529d953ce6bb8bb10d82103c6b952b39c6e2d6490189e925654ede6bb8d730d820cd47ef8be520fd539e6bb8fe31fca438c8fe8bb10ece539c7178fe308e213cc23c8f631eae30ac40693b72182513470a94f1a40623d48c854ef9c5e35dc46f90e11fc611c47788db124ea509c7758eb109e611e41dd8f631eae30ac40693b72182513483e8e15240638dc47a92b329db46a442454eb9e3e4fa2a74ce370b4e41ec4c39202a9cf4c3c2f98ab91ae61b0483e5275957249d2a72cdad180a489aa3cc6b7051a237c6658c7f0ee63a4c74194b30fd23ad41618fa0a9c35294a7094789bd330ac359854b20bd33ee1e286191e4d47268e48f1d211e40dc67d811b1bd133ee13b8cfb1c05538e61586b320c14c060af862924964f1470a9300a9c33cfc1b192b8a43b46c488450478106411a925c0c5062e411a920cf051abe31c44f48d05298e286c920518d99a237542bf876f09e611e474286b70fe20ff473e914b1db24634925869919da4872a59ce7d002651f646f9032a8f351e4a0b54c9835637b4a185479a94e5292a23cf11211d529e79f92b91aee4fa45d880d31faa529c1bf840f1ae5529e7b58ea11f1d51266bb8d83173e0dfc2bd91f5287a5122a52d4a5294e43847f1876708e23bc477b868128723a04a6f8c011af64fa45d99447056a17cc8b18b491c324142a23cbc321c23f8c7808c9b19322ef43b384711de23bdc3409439205235147c78e190ece11c47788eeb030230045e190e11fc63c046758ce919ce339477b86811eaa3b4c6bd93e91766511c600876708e23bc4775818121c23f8ca288bc31e021a045d994790ece11c46008bc321c23f8c7808ce919ca2ecc52a905110262d248d794b91efa501475854799f5236aca0e8eb10f060eeca5e9051217238bca3c54479e06) (ReplayFast.packedGroup 6 0x3574987859d0d6e129ca288bb1192a329c6569303194e429466386b71af6129ca288bb125da437c5a4840f22c54c0e7ea8dad297a437c8288f75260638bc7bbd1a90fb606945dd90c49abb2ec46ae52f79e3e4fa26f4d20927ae1c5c8a954cf99164adc9eb92a91da5523e6188c430925538614090629e4f2ec4793538198e24e0267dcc2f223d2f8e5ff93f2a96704d415785b92189377e70a93e4a5b715fc96d54dfa9be377c6fc94b317c61d9c2388ef11dee1a04a1c8cfb1072514479f90e127d253840798b191c320b5ca478fa91e022ffc9f98e5b1da63ac43c181ab1f760ff479b894f11be464471394cf1dd617cc6f493e90ece11c47788be328a23cfca7094df2966377c70c8363291e3bdc16b8fa90d0250e467d8df91e022c645ff93f31cb63b4c75881ab1f763cdc4a794cf1dd617cc41c90e105fe35fc93e92dd1396488c6ca94211f9137a68138dcf213e38dc2569066a6c74ebc6d7922d20464d8a9becb6114ce453aa67c76708e23bc477b8681287233ec58c8bff27e63c0472d8ed31d6206ac7dd83fd0f064e043f84ddfa9be2f8c3b384711de23bdca5993e929c251443408b190ece11c47788e1905ae0d8ca478fa91e02396c7aa8f0317ce4b746bd93a297cf2ff46d589cb24454b766aa8edd1e294bee6829034a80b150c772909ea9671d9c2388ef11dee1a045f194391d023004a288f3f27d22ec4a7084f9103e3c7ca5993e90ece11c47788ef70d022f8ca1c8e8129be514479f940529c152ce77582b50be6394495391031e0235ec6488d551eaa3b6c78a54058d0250e467d81811c52300462d8c5921c22ec458c881f0ece11c470c8ec31eae04d41579405198e1adc6b78e890f061fc41fe8e77296645246738ceb218a38bc82854059c323004a288681176205ac40f876708e23bc4a028e1918025144340816b103e32443ab8f011f524a847aa8f0325f64c22a02d2971e0233946748e5b1da63d547818f7d258642e4758940510be4c247d454b39c3251443408c910eae3c047d492a127e652d67588ed2a9bf2f8ca28876708e23bc477b8681287233eca7094df296a3c0460a8c1925424a5c94a92718ece11c47788f3f27d23e8c7758ef70d023d54a5890e1199631f476986811eaa228c58c816b1c32034c7d48dad17fe3a3493880b914c206c475894e51e065324a598e2f08f240e47ab54ed985641166019044a96b38643b384711de23bdc3408f5529c24fa45f1945119223b6c9668d77163252d43b394e127d22ec42388ef11dee1a045f194511e7e50e467d8ce519d2396c7698c911eaa3b6c9668fa31dd6537c3458f1f11be53b478186b71c3237cc66591cf07fa1fc473592dca96b3ea47b58f15274635529dac4e50d1613cc30e94c702ee40da9c0c8df0d164f9460d914ea1cf196470690a0a5bb463c7c38d7704de11c488192dd1c4a3b8c8738e370d3e19646d38fdf1d623acc70a93e5270153b646f868b1aee05ac137847117fa36c4941910325ba386c7128e1921cf430483e944d1c2a38dc9018ee311ea39ac87354dfa8a23cfc870876708e23bc477b86812872207c74094df29da514479f90e10ece11c47788ef70d0250e467d93e91762207c6488f0117924a8494a8fa31dd6437c7ab8c010d022c6440f93b5026a3d546008cc9296a3c0c2ce86b7239e0ff476093fb1c2a1674137881f1c3241447ef8e2f1c6e531a9dacfa90d1e4ed474654ed9aaa3d5476d92cd26d63c52a5ace191b112f8e7f190e11e7e504495c8be3282e0d8ca5a53fd93964ff2a5acfe321c25044a4b8e811e7e2f8ca0b90a51dea3abc8148d4527d25384a5a8fd518022ec440f8e1929da207c5d88e191d863dd458c8c0127e63b245f393eb03561e0c6b754eda61e3c9e15a90509ec7364c9114d6f8302331c9fd83fd27fd3b0e60081271d852f9e6d590b917ce488aa53ce1520f52f8e7f190e1292e53845f18e812822529a5f1cfe321c23cfc40f936b1f1e3a5476954e18ece11c47788ef70d0253845f1941121c23f8ca1c8cfaa94b38746d59244a79f2f0c8b291110af64f3c9164be397c653843b384711de23bdc9f494a5177a3e3c7698e951af62ec457a8bc31c320b5c8b291111f5215eca65937297c753843b384711de23bdc3408bcf177a3e3ca528be328223d5476d92cd1c3235ba5f1d4e11fc64384a084d6f91be332c3b384711de24fa45e18f411e023bdc3408f552962438c8fe8d6f1a3a3dfc87094511af62ef46088bb11b062e7c57a9117222a459488894a317c615ec2958eeb1ec63c9c2798fa923d23c0c6f991cf07fa3b0473e8e7729da004ca4190331eae330c3148ddf1f3547a67f591eb23d22e6c6d894ce9e4f2ffc6d68c1120464d249f98f270dba30fc88b926d1b392f8e8fd8c2b18061acc9f18be320c1520e6758ce729055376a6e8f7ca37b284c8de93e30d264182a58c28d0d163c0c79c8eeaa9b33c0c35b94d89e732ff49b754eba54e47043fd54e1a9c243847f1876708e23bc477b8681287253ac67dc76708e23bc491b92971e02326464d9241a0523512a75ce1929c243847f194511fca438c3b384711de23bdc34094a527d253ac920883905ae0d8ca478fa927ae35547808bff1a3a3dfc7aa8edb23fa3c546b78cfb270e3ce47f1876708e23bc47f290e323fa4fa470c8ef728a20b5c7d489cb270e)))) (q (q (q (ReplayFast.packedGroup 6 0x2ec46bd848f28e9486e6058517243551d6a3a91029d9f3b3c34c52dda5ba3864a2894df1a3e5274780876708e23bc477b86811eaa3b6c5e191cb254e3a0412492ab1b5a35dc5ff93e917622f246b194d1081e4fa2a68d1630af6218441494d0a8a35274a6f876708e23bc468f8f0117863bdc34091cb254e3a0496e945102963ea2953d2dd29be347ca4e8f010ece11c47788bc31dee1a048e58f551db633d4a288f3f27d2358c9538c011db62ec477894451c3230048708bb1254230645e58bc9182a3bc46bb8d5d1dd640f4a308e191db62ec495092ed28b63c0aa30cfa928c2507486f90511e063d5c71786b70b3a3ddaa22d2ab0c9e3ea4a2292b3174e53da953cf1f27d14bb66008bc917824bb495552b785ce40d44b18867229d4e566d19394a5bb52743b384711de2537c68f8f011dee1a045e48bc325ba4adc7aa8edb254e515494a541d9b5a2ffc6db8d771b0653cca0e90c1289a2edc5139173235e499ca1e9124a54f1d9c2388ef127d2537ca4e94511a3e3c0479f8d7717623c7c95394df1a3e52747808c151fca51443b384711de22f0c77b868123963d5476d8cf517923064950927124ee237c9f48f1f1e7e52c463e8bb121c647f470c93711f525124a6c52a79dd617cc8f98b31095a4a9aa24cdad17fe36dca79944928a54ade9f494df293a1d9c2388ef11a3e3c0477b94511e7e1a045e191cb1d0230045d88f1f256e38a4a4e94df0ece11c47788d1f1e022f0c77b868123963a0460094cd252a2f2496e94511e7e4fa45d8941929a54ade77582b50be64a9c3fd91b929a553363b384711de2537c68f949d1e0235dc5e18ef70d02472c7408bc928a24fa45d88d6318025334a6f8d1f293a3c04950876708e23bc477b86811eaa4fa495b8f0318021d9c2388ef129be347ca4e8f011aee514479f93e917623c7c2d894eb1be6333c3b384711de2537c68f949d1e023bdc3408f551db62f0c8e58cf527d22ec46098c1529823864005922114aa3924a1c9050a99b3ea4347946125654ade6008bc925d952767f190e1292e527495b8e8104923f8c870949d1e7e42949f48c8b1cbe53347ea8bff1b5a3a54769911127ad53367f190e1292e4adc740814b29394ade6008fe321c23bd475794972052351479f90a527d22ec4a4e92b70b2a53347ea8db727fa35ec2478e95297a3b0ca4d8f271eea3a846b7930ea7fb3f8c870949d19164f5c9548ed2a99b527432792b7a56e3f8c8708ef51d5e525c8148d45293a322ca6693d725523b4aa67cdf31d414adea4e8fe321c24fa46008c8b256e3f8c8708f3f293a4fa4a67864f1cbd4ade7ea92b727ae4aa476952b7891e4ada750ce951aad397e72f9152a99f30047f190e11916385ca678de925523b4aa4ecfe321c2525ca4e8e811e7e504495c93e917620d8ca0b8d771d420dfc2078d729d433cfca0892b901a63f547b58ea11f1d50fe6ea87f11d82452c2728d17287e40daa51c4df257552767f190e11e7e4fa4a4e8f2b1802528c7ea93fd1ec6145c7c78e951da53d8e2f98bb11e4e204c5a491b11ec6458aa51cfe3293a3cac87094111e7e4ae485293e929461d5ca0b54a398022e7c5ce8d7729463574307910aa93b3f8c8708ef51d5e525c8148d4528223cfc95c93e9293a505c0c094bb1fc64384a088f3f25725274a0b94b70eae3f52a5dd3eb198e37e43ab94c11faa253ca5d549da7d2527476994991f1d50e6a2b9052a07b389c09a903d1ead4c260c78f169eef129c64a8ca7195a3ddaa6fd4df0ece11c47788ef70d024c248708fe3287253547408c971e023d5476d8bc317a235c43b384711de23bdca6f930921c23f8ca288681287253547408c971e024fa40a58fa91b5a35dc78f8bb1030a53d420793e8a9eb47048f98d730ff6249436092a7269206fc83e4d7184924a8aa29cdb11aee2e6c0c29453289a43049118bb7017235c451354f797622d242079162a9ab3004a6f930921c23f8c3b384711de23bdc340943929a94ace52a94db8b3e4142a6ac76708e23bc477b8c9721c23f8c780945127d253549f48f1f0ece11c47788ef70d02325c8708fe31e023d5476d92a117862ec45e894db1eaa3b6c5e18bd125662f4497652b38c9e4a8aa6dcf030c9e4a8c6bb94eb192a324c8148d451c32516aa6acfa91e3e2ec477894d5174e511281ec1271202437c81e91790f3d51866d6806323d65134a3090c0a88b29542cf92a720a246e43fd54d598263c7c60c840f29a953ae77582b50be653aa976cd77176228dc52a91e900c6414262bcc57244535c68d794e4a613537c9848d7117fe052c7ea53038f7a421a6b8d30927d2537c79f8d711d2a3b4c904814b1faa4c0c8528dad22214c0e1249152a22335ec5d8829115ea444c88891b1299648b2a32c08d15ea445a6b8d4df1e7e322c9eb8e951da5397e7509208a5ef35dc88153099e7e537c6498c952612537c6b38c011e7e514485293e917624bdc72f8c111af63a54a6685950c9e3f5424794bd21be3c9c7ba930f293635bc6ab4e5fa9be3cfc64593d71d2a3b4a984cd452052397475092089adf1adc6b7549b9762300485c88ef10be360c6d5949b261152f66bd8bb1169252f4a5c91631b3e36ac72f85f31aae373c9878d71146a1adc66394652861533679f8e951da648246458de922a63cfc74a93e9299a355c8528c011af6) (ReplayFast.packedGroup 6 0x41f29d4d17d0f3d507ea688e8125063bc46bb8ba926d62d248b1941f1d0235dc307936b00c647ac5d48b4922c63bc440f8f690b822ef460093a91aee50ac8b186971de24b7464892371c9a44548858df31baa32046488cc919b6360c7b78d8f1b6a30947638fed17da3c3c76f8fa714ce4b5c73e94af170e4d82885d10b05521adc6488cc91c4a35dc96e8f6f21823ed4a268e151c6e1f947958fe3240607ec7639027097a3744557909aa2173b2479f87e51dd544566bb91631de23a8479f87e51dd54ea695c8f3f0fca3baaa0fcfd50fca3baaa21cdf319923ac475982b726ca471c73e9442a9a34fac9418ef11f1e3b4c9598ef11dee1a047c78e81175235dc60092dd29a23bc477b86811f1e507c6d393a921c22e7491b8bcf19922ea46bb8b9f221a45f47aa91eb0f3e3c0c7d591cf0fe23b0427292371c3241f471b8f8ca7533b4c79f8e94a83f2e7491b8f8f1da635dc5cf941f21c232045e78c8f19923bc477b86811da62ea4886917d1eaa3ac48f9879f1e060adc7128fab239e2f2c3f88ca3228239ec9d4942ca83f3cfc74a54d1a9a2369ca0f94110e2e3d548708f03222a37cc66484e51e3a3b048855115a22a1c5c6088ba91b063004a64881f217223bc612911ea9931c5c6088da7175235dc6c18c011ede3da4a648f690b8238947f18c111b4e35dc6c18b9b0f3e2d24031916523d6513483e8e3701b208f47968c2524063b1c7f68549037223bc1a49175211953267d590b9120223bc7ab8e25184a3b1c89081b913c247ac8468e3720f944568b18d731692218488a9051019241f2a0fcef70d02355478a8f551db5442e9b28425288153467c78ed31eaa534478153eb9d02183c5de92831de235dc5d4936b1dee2d24031916323d63894a1593eb1d0235dc307936b00c647aca158ba91692458c7128ef11dee1a047aa8bbd25ba332488590e1283e4dac40f8f690d2e2e7464892371c9a499aa0fd3d71da6507c78153eb9f524fac95c8ec9198e48dca648e7d13aa37fc6638c810fe239ec8a0859d191e328c841942d142a3cc465a8e2b026a50faa68ccc9283f3ac475982b7283d499e6488c9f19463f8c6648d770c1e4dac03191eb28562ea45a491631c4a1e7c8bb881f1ed217047b78ec716a60d3c0fd93051ef63c3c813933d1796355c7588eb31bd6499c6da8fa70d8a23947068659211a53448535267a1823ed4a268e151c6e426c90154d1a3c6038a5e5c34f0b3a51040dc935aa67b1e7c8bc881f1e8a16e499e83171ead442e6648cdb1dea3abc79e8f3f20524fac95c8ec91a8a375435b8df32882320415487f11d8239f465191411cf62e1ca169221196a345ca57914f1a5a2b4ca0ec1b9069e43e2941cef125063bc4a0e910b1de22f2ca6890e11dee499c7788ef70d0239746ae8ed3207a05ac8d78f6924e236c470c8d7714ca41f471b90c11c2a513434b881319923bc477b8681173e4b747b78bbd26d6509c7aa8eb31d623c6476d8e4d24164b8490190dd191e323464f8ca31fe2351480983bb11ea409c186909b1d8d49c678a8f551db540f672e903d24e22fac6d88d771efa2ff4914945b173e38645de8f551d663ac476d920b25c243746478c8d193e328c7f88d451bd636c45fe9227057a217c70d92291c7e3df46bb90c120fa513470a8be51c6e51845f992ed1aee2e7c5cd8db11c522fac8ba8c1f224a497457087cf24694bb6976810f204d518671b8e3f173651848ba92ed021e409aa30cd7718424412938cf151eaa3b6a933cfa9280d507677b868126be455470c91531d02499ca0e5283a5063bc49388e5d1de2525c77b8eeb0d025184a0e5283a2a6505c7758ef70d024d7c8aa8e8125062ff45d4947b1f854a0e78a8f551db551866bb8db128c246bc5328ab91f6951866d88bfd0e8248a2938cb9d1d022e7ca1792711b622ff46bb8ba928c23e3c94192291da6217c94a9041221a3a548f98f3f042e3baa938cdb117524a549b5526797fa04f45d490b910262d248d792951b1e364c8b18bb797fa2fac6108c25247a08ac7f6529597fa51da959ce951dee3ea29f8d3f128393dde84a8a29211d507678a8f551db5426e6f584af21361324857545b973e12ec3608861183e30849308d7317e645aa976c30d1f9e13941ba919d1cd63c146ee90a2a2eb38a48ba9179246b48d471785b920c63d5a885cb9d1d0250bc885903d1d01518650991af10264dac8be510b973e46bc8fa910b10263a0470c8e9ca07b2ff46d892291c322ea46bb92fd1842458a6aecdb117fa48247c78e5d1d02183c5d48e9d1aee4bf44099163235e308491454d19e7e53425e5cfe321c2505c7f190e11e7e5342a22d4071f1e183c74054d1a9a23a5476954d19c3236c45fe94071f1e3a045d48e9d1aee4bf44099163235e3084914543797fe4a847698ded1bf63ac4949843b286d491e5ff8e8d27e638849238eb09ee701947b94d63976635ec9a352d9a7d24e849c392d8a7d30c7414892d8a77f30c49df53f58b82506c7d38d1b27e94a9e91088c5219d39e63148a971c9239e472a51cb875641a2654c57f18fe32a48194f01815e3f6a73cccdd20fe39e47275031981a408c818922c9f0b36b458c8bff1ed6481c74d8ab11f0a408c9bd52479bda491c1fe9430a93b4f8c82f54df8e163dc2991cda3264551464648f7e9cdf1c2c73754759816)) (q (ReplayFast.packedGroup 6 0x40f40b58e5b026e49546ca8be11e063be4803903d04de396c64b8c911e063b848568d609df33d5477f8ef90d0148d681e816b1cb63b4c7aa8eb11e063694604854b24512f866049228a15b4b345c28427215940967ce8fe5200e508c76b92dd1ede3b1c78c8edf1fe640f40b58d1f1a3a33a46728c9b1932325c64891471a8a371c8e687f10c9a17dc81489dd01a249c47718edb1c4a3d543409019299a4ebc70690a11bc2373c9d592fb1e2e40947708cd114ce484468690a6a5f7130c66c87731a2a4bec85354cd9fca31fc81e8ceb19ca36f496588f71e2e4f7c3b98d150c95508e78c903d1e7a325c6489423299a3f9464c8c9b17c227746e394231e32306c91a87f11dbe40f468f8d1d28ba4ebc968933505ae4972a66d019202a1a045d8840f1eaa3b6c16b92cd1aee440a784d03d1e7a325c648925d266a406480a86811762103c7aa91031db635dc96653358fca05ac5fe8741245236546c993f3a4aa4c965fa910297c33f94a118f19183648d43f88edf207a05ac68f8d1d19d2339464d8c991dc63894703822f234e2f84a2e93af1c1a4b448508d811b9e49745fe87412452440c6ca8bf524a92f867f28c9b1932306c78c8ce519d23b8c703822f234e389491a87f11dbe40f479e8d1f1a3a406480a868117623d545f093af1c1a42846c0910297c340f472d8dbd27be38fc1a894611e0548d66748ce5227e39ac7038ee2a8bb3f946de8ed725ba3dbc7638edf207a0ffc72d8ed31e7a347c68e8ce919ce326c64c88f70e3a53647ee91ff0d023bc47aa8edb24e22e7c7528d4516a61f9492a8c2d1c9e394c53190ab1f8a367c6d487551d623acca2e8efea9b3076c9ef54239fca3c6476f903d1a3e3474a1190191fba076ca6c8fe51dae4b7476f94231fba3c6480c8f6f1d8e3fcc81e8d1f1a3a33a46728c971922383491a8e4926f22f1c9908f171db6130c7d192cd1b9e37f45f090a0a46b3f947068edf207a2c646748ce51936326491a932117fe44949d08dcf264a42844ee85431b8e3b9441c909f1c321e0c9f98d60a46b3f947068ed71e324b7476f942320323f7461781db19963dbc7638e5b19d2339464d8c991db649c45cf8ea51a8a2d4c91a8bb127424cd46e78dfd10723c0c78490a0a9b34ebc6de8d64a84740f458c8e5b1da63b5468f8d1d19d2339464d8c99192e32443408fa926e23d549bc8bff224a3b6c9389493259a2e7c752922d24564fcc6e78dfd1a8a4eec71094231d61512677b90190a6a350a9b8ced5192e32443408fa926c74d8c7aa8edb292547f67f28edf1caa40f468f8d1d20323f7438e8e78a4bb401c64b8c911dc2497496650e3a63202bc1238e77290552c60468ec4a4ef48842129210a4bb40f472d8f031eaa4974340528b9bfa421a9d0cf9d207a2c6464b8c91259a3b6c99092ed27424e1c94552ed9f3a325c648829125d948d681e8b191daa44947d4925da0323e8c7ee5125830a4d22976c31d25154d8e81e8b191a3e34749b1546199960a3435b8eb4a6c72ffc9b1501399d6339463f890aa7173f9476f903d02d63b5464b8c912716404c7d4932120323b6c81292cca02740f458c8d1f1a3a36ac818538ba00e40f458c8e5b1a3e347464b8c911e063b8499092cd1b5a40c278cce3d1fca3b7c7f9903d13263cf468f8d1d1e3238bc2bf847909e63c5c5e38c03184e417c9d39061183e394c4068e4f1a8644bc3ac91fe9e33401c7ce92dd1ede40f41378d1f1a3a33a46728c9b1932325c6488f191fca1a2c96e8ed71ede347c68e938b1c4a332c46f93051d8e3fcc1a78b53287e423c272837501c6466c73891a31cd63ba48f190331966330c8098ce919ca325c6488e0d21ce37846e79087214e42f44498d5ca0274ebc965947f1e2d3c668a38d451b8e43943f8864d0bee158c81489dd1dc638945518cf319964c14a1f92711db63d54a138681275e3bdc70690e71de237846c08dcf2652429c9d58ee10a6e51bc6d8944d1dfd509e7f290071fe640f468f8d1d1c8e36f49658f1709ce433c81a90cb17f649541a88ee11be64ca2938ce5d192e32449d8503d9fca347c68e8f7f1dbd35766828698a597309c6de92caa87f3f947f98d1f1a3a38fc3628867275e3c5c6de8c2724a94e2e96e8f6f1dae4e2c1a78ec6a9db2744a76538b99d233949c58ee29e632ff41a89494a2eb344c869532d99924cb2a64cf211dc5426e72e92b31da64822901ce4d1e1a1a5a9b0cccf1be63b3c9104c5f9f1e482472e8b9f0296317a5e2cbbd178a48249eb8e5d01a6317aa21cd7728554a7e63f8c7d23fe5046a088f3f257133c677a8eaf1a8a40a479f94069fcb3f9467892dd1e1e3dba7a0cc971f3a32449674fe396da3e768038f9c9fcb3f947f190e11e82429694f90a4a6cb345c6408c8f228239ec3fb82450dce38aaa68cd352059507666d8cc9239e375464087f11d821adc6488cb51a2e52bc8a781d31a565072a0fd41f29a24a0c7788f8f1da64acc7788e8126ca2e745cf8f8f1da62f3c7788ba91aee443474a91f31e7e1f947755365a21633247788ef70d023e3c7698ba91aee4b747b78e951eaa3ac47598f3f1e0637ac15b93651dd6510c73e901d25024cfc63390af19fe1f948818f691d8d442e6d38ef70d023e3c7698d771d2a3d5479f8edb1dd63c546aa871728662ae483e51159aee369c38b94331572) (ReplayFast.packedGroup 6 0x40cc3f48ed92306464434c8783164e487c1d29242a3533c24146938b28c1381660d8f1919b2508c68f8c97206a0d843268ec1233639c48d2913f1cf6381480988df28c22d4c784883905ae40cc8d48cb30f06487c34c54279fca3e7476f903d152e326c64c8c971922451c6a287f10c9a158c81490cf24e2392476d8f550d023bdc80c8e99151a12b430b8561284e415472a93e9264153666de925529b22e2c77350579a9a48d29c5ce6520654ff646f8ec11ce2518481988391e11519ea3390b29ccf1a2c46f908f1cce40ca888cc9b19320d844fb91a71e3a4442773ce991dd52f866fc92129ef335fc0078f78a08b40f468f8d1d14c633749bd50259f463baa7bccdbf13763f2278ccfe51e323fcc78b8edf207a264c79e8d1f1a3a309c7bc90251c5e1e9c5e390451fca347468f8edf026e3e52822ceeb208a350a812cfe51ef23b5c96e8f6f1d8e3fcc78b8c2718363c6481294231dbe40f458c816b1cb63b4c79e8d1f1a3a33ac6728c9b1932325c6488be11fca3fcc78b8c27284640f474c8ee71fca3de478c8c7f204a3fcc78b8e5b193632642a5813720321a047aa8edb1e0649c46688dfb173e3a946a293fd051a39f400988df20653b9e0fd92c497c33bdc7758681026e3d5476d9271173e3a946a28d4d24aa36545f08f0319a2299c6fd8ea90fe2386489f8e7b206238149598f4305ae42b27bccfe5200e3b5c96e8f6f1d8e3fcc78b8c271e324094a11903d193632642bf86c51ef238f47f290251dae4b747b78ec70d8a1a2c78c857f069e423c2728ec11f4a247473b8e711fe63c5c773938b06d61fbc63f94231a3e347482b857f1dae4b747b78ec7207a05ac72d8ed319d6339c29b88e51a0a432466a8a971de23a646a18eff0e6629744d48e1920fd335677b86811eaa3ac47818c090a96525282bcfb720ae335446f90329ef3451c6a291cd0fe240a406892711db63d543408ef71d3237147bc92550a9649767708cd11bf61e1c9094f7999d633947128b8b1e853e966fd8fa4a7173f9476f8d1f1a3a2f1a773cc9b19323c446e391118d1653ae1a7908e9e333f9476b92dd1ede3b1c7f98f17184e306c81294231dbe40f427c8f3d1cb6347c68e8bc71e961a047aa90991e0637ec5338f191a9a53ac09b90151dd61acc5d88e990ac2124aa75cfe51a3a347c76f8bc7180640f44c98f3d20be3e543599014a133309c601899302d6152c82682bd24793d2e7f28d1d1a3e3b7c5e38c03207a264c77b8fdd1d321acc9df93a726f53c666658e5b1936326476d8f0324e24ca43c38b9f1d4a1fc47608d45227e13941a78e03212940967f28edf1a3e34749d792fb9fca3fcc78b8c031dbe40f44c98d1f1a3a361461392cb13c64bec601903d132636e43db904d06922e9488f52fb9c9e394ca5ec6bf08d64132739c68b1996237c7398f42a8473f9476f8ff3207a264c68f8d1d19d633a46729423297a4ebc97d94bd204a508c63f8f1919d633a467287731a2a48d47128ee31e96242a97dcf17184e4b2c4f18e25081e3b8c4ee8c0323a63d0c71789c120bd48d67f290071a3e347476b92dd1dbe4ebc6de8f6f1d8e40f40b58c97192248d471f82c324aa4f7c5f88bf511be3adc41c91031b2635dc9148ee1259948d67f28d150ee6336468f8d1d1dae4b7476f93af1ede3b1c91a8d150ee633646de8c7f1dae4b747b78ec71fe640f472d8ceb19ca0d843268ec11cf6192ca6693df20320d443408f551e0625641468eb4a46b139c81a54bd9fca508c76b92dd1ede3b1c76f8ce919ca325c6488e471c1a52f42618cd90ee6345491a8d150ee633642618c97192227742a1812f1d76468c8f1902b25f60bbc4a58dfd217948d68508de11b9e4c7472a894b246a3aeca3f5235825642f2a5ecfe51c1a409476b92dd1ede3b1c78c8ff319d2339c6728f17297a37846fd8df11bfa428491a84490a6e12f47839098a97b3f947f98f17297a39ac6748e0d19ca42846e78d81204a508c76b92dd1ede3b1c78c8e33207a09bc72d8ed31e7a325c64894d329d64b348888e3f0a9604dc80c8ee70d023d547818cd11d523cdc3f790a70a6e239477f8eb116b2369ca1c54bd9fca3b5c96e8ff31e2e38347b78ec71e32347c68e85f70ac652f466a8cd12832415c70c86d7271552f67f285f71dae4b747f98f171c1a3dbc7638f19297a38fc67f8a671ef249742b18d1f1a3a3be292ed25d1eaa1a04a2e9018a97b3f942b185f70fe23b5c96e8ff31e2e38348128f6f1d8e3c6468f8d1d1d52429c843853711ca3be491a53fd9cb638fc2a5813720321a047aa8f0319a23aa2888cfe519d2383467290a11b9e36047718e25184e4094a118ed725ba3dbc7638f191c663b7c81e8b1904de396c7698ed51e7a347c68e92551b2a40c48888fe51dbe347c68e8f94a223406477386811f523d5466a925d12b2299c9088f370fde429c29b88e51dfe3ac45ac9439970a41eaa75cfe51dbe347c68e8edb1eaa1a0480c81371f29534e64b8c9129a63f9476f8d1f1a3a325c648808d0212355478a8edb1eaa1a0480c81371f29534e9668edb1eaa1a0480c813728b94bb60c292eca8333de467f9086a4bb40f40b58e5b192e324476d8f03259a36c45f0545d9fca3b7c68f8d1d1f2942b67d192cc9df30b5c36b9056a46b309c81e92350d0240643f281371df2366c92a4ef9984e))) (q (q (ReplayFast.packedGroup 6 0x534e7f28ff31d6e3c5c7aa86811dee3bc4a138e371dbe40f454b8d1f1a3a38940bb9019184e4b2c09b93af24aa05545208dc11dfe393c5e385bd1ca6040ca69907e9d6f3f9464c8c9b1d6e473406890e30ee634548098c7f19d633943258d452052451c32690e519b23d543408ef7284e38dc76f8d1f1a3a53347f28f9d1a2a3d543408ef71c6e4b7476f8f6f192e32447238f19205640d47248e5526424fa486d8e9900f6139c67954cda75e4114a668e991c32436aa66ce25284e3fcc0bb94cd2031436e7ce903d152e347c68e8c97192215849df927d1c9e3a6c72992f5240d438e7f28f9d1932326c75b8d452052451c42a8f550d023bdc77894271c6e3b7c81e8a971a3e347464b8c911fba438c86d8d431c0618a47e493af0cb21d7c3c98e9927563bfc2b0946f135241e2701cfe51f3a3d5434090191dee326c64c8eb7228e215487190db1a863f746a290290c9a1f8466c942725ba3b7c7b7903d1a3e347464b8c91095a380c2568ef11c6e40f454b8d1f1a3a411466e8e4f1ca622dc7f48fe31f3a12b471b903d152e228c64b8c9102b222dc83b939315ea51bca0d4fe99fd241da701d3af1e32380c0aa93ab28de3e1499091fd1bee4a9a7e4cf9d0c5238dc81e8a971a3e347464b8c91208a33747278e53116e41fc83b946f0ac24eac5018e98a74323149104fe98ac23a6286dc0af2905438e7f28fe31f3a3d543408fdd1932326c75b8d4520523bdc77894271c6e3b7c81e8a971146347c68e8c97192238bc279866f2032350c8718fe51f3a3d543408ef70cde350c279901925ba38bc7ee8c9919363adc6a29029228e17dc77894271c6e3b7c7b7903d152e1bdc68f8d1d192e324478c8e0302aa290470693ab1dfe51bc7c289a9050241fc99090791c9237dc57a90891d363914903898721b5438e9d7904519ba393c7298159116e41dc9c9856115ea51bc74c941b9d363b2c9038193018a538477f4e039c063a6275bcfe51eaa1a0477b94271dbe3adc71784f30cde1dcc80c8d431fba4a665d8903d1f4617cc7788e3705fe13e468f8d1d185e508c2498e9915ea1d647278e5302b222dc94c8f9d207a228c64b8c9102aa29046a98eff240e0314a705299a75e23dc94c4eb7a5ba3b5c7aa86811ede33ac6728eb71e3e3f948038bb125ba3b5c6c18cd91eaa1a0477b8ef1284e38dc76f8f6f207a0ffc17f8d1f1a3a325c648941b1fca2ec46c18f550d023bdca138e371dbe40f417f8b191c8e438c7248e55264244947f48d951b264e840aa8e99001e3f22871d2dd1ede3b5c78c88df19b2438c6618ec709ce433c1b08e7127fa1a2c81950e3a5ba3dbc77b8f1919b2509c871902b1a860d843148ec125a23c22a0dd3af28363de48228cdd26423a647278e531b7a103c9ef8ec711ee0d445a9901902ee280c34f8bcb1dfe3b843aa92cd1b6a41ba75bcfdd11be31fc68a8eb70c961a2c3a9887520323ba48888ced1d8d444668a8cd925ba3dbc7d087e509ce48d478c9034a847103c6bf85611b8a3d92784cbb1207a13e4617840f0926158474c865902aa3c2278cced71e31506e68f8d1d275e36bc7f481b31ca6506a7f4cbff1b6e40f458c8d1f1a3a3a8c9128e53025a3fa47274f1989863b1aa52c6811eaa3b6c81e8b191daa396c64b8c911c9239547d494932949509ea138f1919b2508c96e8f6f1dae3cf46758ce51936326476384e7222231fc3b98d150c960b4c43a91a71dd2434c81a80a110ce415a888cf19284e3b5c96e8f6f1d8e139c66c94231e7a326c64c8fdd23fe1a0474c8f551db649c45cf8ea51a8a49ec80a886709e644441a790351986399a93dcfe519363b6c9388b9f19323a946bf81fb1a8a2e746e28edf207a0bfc4518e5b17a6347c68e8c971922185c99a8f651ece3c0c1b48913058651841468d551c9e3b0473e8f151ca60d84009870b1d72350c29a80c502b240e4a70927b1ef5509e7f28f1928463b7c81e88a309f23cf48708e5b1a3e34746748ce71936326464b8c91284e38bc279866f0ee653646178e0503b6380c8138e991e523bdc3408f551db649c45cf8ea51a8a2ec47d1933509264b347818af50eb251846aa8e4f07fa3c547298f070e1603149cb815929c2389c77f8b272139380e0ed8c2f207a13e42b08bb109253816617903d09f23cf47758e990ac22e2c5d88492a9b33b5c96e8f6f1d8e3f9471f8edf207a3cf468f8d1d09864ebc61794d8a84f3f9478c94231dae4b7476f8f6f207a3cf468f8d1d1d8e30bca138e3f10ce130ca6c93aea84f4b7476b8f6f1d8e3c642738e3d1dae4b747b78ec71e323364a1194271fca3e7496e8ed718363dbc7638f1919b2508c76f903d1632347c68e8c9b1932325c6489111219e40d47248cc31a2a38141a789e1228e351480b837520520e3c9388e031db6424c7aa83990d024eac77b946f224a3a646a19321021e39e2702cf1919b2508c64d8c991cce451c80b8375071e380c8465427a84e381478c8cd91a3e325c6858d0f18e231b463591a51e32336468f8d1d192e32d46618d1520661fa400981ff1f0e3b648c18d6d1cfa3ba48f2869928c2433c78482d72196487c6fe9466a34b40d41b0919d1dca3b048cd8e71234a3ad48198e831e1232cc16b8699243e37bca334e059c0a32d46618d1511be2d4c9fe836100de43e486791a911be336468f8c971072) (ReplayFast.packedGroup 6 0x1d7c9668d771b6241f47da94b097a73f9496e8ff31e963c5c75b94271cb62f4ca69927b1fca4b74a138eb71dae3fcc7a58f1717a6534c5f78bf11ede3b1c2618c1b19b2326c76d9271173e32647528d451dbe3cf41468dfb12b24bcc75a8f371d8239f400587ef06c2004c784903d0fca49546cd91029e134064784840f20521dcc80a4f098d022fc42618cd9207a1dd472d8ed31daa49546c68d951b422ffc49a85891f520e9491090891d6639146a7527b97fa3c0a5e9cfe51dae4b747b78ec71fe63d2c78b8c9b1d6e3b6c9388b9f19323a946a28e5b17a649ec3a08f091e0549ee7f28bd318423b5c96e8ff31e963c5c7b78ec70986336475b8edb284e33ac672927b18fe345477e864b09ce3d3a93dcbd318423b5c96e8f6f1d8e3adc76d9427207a3cf464b8c9124f62ec4702527b9fca396c75b8c9b1db649c45cf8c991d4a35147f98f4b1e2e3c247818b5309ce130c7238cd91dbe40f40b58ed31e7a40547ee834f0d023df475894a511ca49ec8674f4f9e9e21d277ecbb1207a3cf464b8c911c0b381471b903d05fe325c6488bb1272e4b340aa94231d3138169cb8eeb0ebe4b3293dd195048d4e5e6bb91029e13237c261828d25a23b0473e836100264d0a5e9cfe5183a308476b92dd1ede3b1c7238ff31e963c5c75b8edb173e2e74a13903d09f23cf45e98c97192238bc279866f0ee63c247f28c1d18423b6c71b8edf207a03cc79e8c9719224e5c81e82ff1e7a508c93d5397a72e055452092cd1f4647fc8338ef11a860a0477f5397a07a228c27c8f3d21c2347c68e8c9719223a648138f2923fe2ec47d18493259a2bd43ac80571aaa393c77f8f151ca60a049cb4f099dd640547788d431e122ec47028e1d092605545208efd15ea1d6477392cd1dfe1eec4d4917d1ee22b344c380c52231534e7f28ed71ede3b1c2618c1b19b2326c76d9271173e32647528d451dbe40f479e8e5b29a640f40b592291ce6364c5fa8c252205534e781828d1bf6256490b83fd1e6e3b0473e812b06c2004c97994d31fca326c9388b9f19323a946a28ed71ede3b1c73b8fdb0986391c6c18e371dbe40f40798f3d192e3244403815514824b3492e8d77205238bc83187e520d1418e77590151de22ec4617840f27be3bfc6ca8d99223e418c4d48d42a0c7326c9388b9f19323a945d88d451c6e40f445184f904de237c47783491d72350c31490630926389c77394a72321534e6a694d3205237143b993df202a49ee93d91fea9a7326c9388b9f19323a946a28e37207a03cc79e8d4d1d323bac8148e2f20d140a646f934399b240cc661947e9fb733ac673866f067203947ed52f3851a33644ac8dfb242e3b041b084e51e6e04ac3f8913f0986391c27985670cb21d7c1a792f324bb336464b8c910ee634548158e55217939ce6c1816b245248f46ca8d8f045649545d2911e9e973f9475b8edf207a396c68f8d1d1e963c0c5e390989e973f9476f8f4b185639ca7a5cfe51a3a347c76f8bc719363adc76d9271173e32647528d45051a33447a588df0d6e3e5492e8e2f0e664d0c8148fe519363adc76d9271173e32647528d451e96347468f8edf178e3e5492e8e2f0e664d0c35b88df051a33447218ceb19ce325ca62903318fe4a7ca698d4326e204d48e78e8b218940a680c902926e2004c73e9280a687237c1468cd11e7a33ac67392d107fa39f473b8013205239fc8ff93431a854976601903d1326309c82f5029a07a264c79e90151dd631fc8198e2f0f4e3aac97dc80d1a853d2e7f28c9b1d6e3b6c9388b9f19323a946a294271c6e3b7c81e8993152e3cf472d8d1f1a3a04dc7a58c7f13c64ebc5e38ccb11be152c781828d1cfe4b447758e7d1c32004c8198e2f0f4e300c83f8d43101a22dc7e5937a9dcf3cf464b8c910ac22bd46aa8f1502124b340aa875f1dcd3d2e7f281371dbe3cf47a58fe51a3a347c76f94271c864bec9d78eb71db638dc64b8c910cb21d7c3c992cd184e3f9464d8edb24e22e7c64c8ea51aee351446f8edf207a09bc79e8e5b19d6339c73991ff1de23a6477f90291c5e1ccc6a18135218a069476092d11e0638646d8944ca0533f946018edf207a264c17f8d1f1a3a4e9c7298c1f184240a47274f4ba02a30ac739502992263d92739cd1d1a3e2f1c6018d83207a264c5d886b329c64e9c1a48e53223e36e47274eb79fca509c76f8ff31a3e34747aa86811d6e3c5c7398fdd185640a409b901925f64ebc32c8f4aa0533f947f98eb71e2e3d543408e731dbe347c68e8bc729a73f947f98f171fba30ac601903d13261acc82f4e739fca3b5c7aa86811dee39cca698e9918fe4b747f98eb71e2e509c71b8edf1ede40f44c982ff1a3e34746758ce7184e37147638c4f203207ec9659255287e4ebc2a590290d1635fc7b289131996237c6018e4f2066394c3f493a71cee1ccca598d42a053401c64d8c99228e35143f8902924ba49c2627cdc5184e262ca2ec13724a939ce7f28ff31d6e3c5c7aa86811dbe347c68e857f203204dc7ca54d39fca534c7f98eb71e2e509c71b8edf207a0ffc4c98d1f1a3a33ac6728c9b19322f1c7398fe51fe63adc78b8f550d02509c32c9019026e5172739d3af1ce647340688f430d66337472789e3189e394a871c7e5259539ce7f28c7f1fe63adc78b8f550d0240f46758ce525961f942078e732031)) (q (ReplayFast.packedGroup 6 0x440c6cd8d9324aa2fc49144d9797de48a2a4acbfd29294d567f28ed725ba3dbc7638ff3207a4f7c92a8e69184e3c5a960d03d1d024b045d493549cd33f7466684e71a2a059ca759034a15b509c81e90ad1d02301c5d48e691842440c6cb8d93183a4d4a734cfe51cd237f48569235284e3a045d48c0719362e7c64c8ea51a8a4b747f98f6f207a05ac40f8f3d19d23394960923d1b2636946d58e1b220638940fd8fcd1bfa4b747b78e5b1da606049b38ce919ca52c29b3ce991dee4acc3408eb10f064d9c003919d1dca427c6ed82a91e094d9e76b90451d8d3f367758e991c1a3b8c09791e3210e386478c8fcd20a1511e6748ce51b0235fc8508e98a60740f47068e991afe07ec8814e69a15a39a4a138e81175240f46d892f718424b02734d235284e3a045d4903d19d2339464b8c91259a3b6c7aa86811dee40647348ba9207a4c0c6c98c2122054c0e7ce8e3f1922325c9668edb175240f458c881f19d2339461091031b0235ec6bf8d531d32481c70690e7243604bc99091e31bee421a734d2c11b3e364c8818e2503f63a64a58ce0d1dc604bc8f1908728321ef46795235a84e3a045d4903d0e824b046c987e5220542b69388edb1eaa1a048568f9d1fca49c476d8ff3207a05ac64b8c91246a3d543408bfd1e9d48d69d58bfd246a3c5c2a594b11cd237f496e8f6f1dae4c0c0c08ec70d8a41141a794469cd335846d29228a15b42b480c5447a88e1fbaa58cfe51dbe40f44c98d1f1a3a38bc6138bc720bd48d67aa86811dee4b7491a92dd1ede3b5c78c94b11d8d48d67ee92351c5e2ec46fe8f6f207a13e476b8ce919ca103c6178ec70926158474c8e0d1b9e506473490e6a46b333496e8f6f1e323b5c76394eb09ce433a6a6ce0b1a224c72a58c1671a2a326c64c94eb21a234146838fb70fde3c446e38181211d53ae64d8c9906c227dc8d38f1d030253aa7a7cfe51b623b5c96e8ff31ede40f40b58ceb19ca48a47638e3f0a96308478b9397176a2ec47ee8ccd09ce34540b38f4f0c952f4e7f28edf1a3e34745eb5303993632648a385f721ca41146798e0b2605411647286c51f6d3ade7f28edf1a3e347475b93af208a2f4c7ce8d93192e32446d894b11db63d543408d4d27561d7c85690189a9b3bdca13903d1d022ea488181fb1d3219643f29018a963509c81e8f3d192e324493894b1259a3a040aa8ba91a9a440a5e9cfe5200e347c68e8edf1d6e4ebc72d8f031dc23d543408ef7207a325c6488bd3259a48d481e936726e148d674c865920323e8c9b84bd39dee40f40aa8e9925864dc2856d3352079411682290ad207a05ac5fe9228a15b3f9480390451a3e347476f8eb7275e38dca13903d01e6396c7818ee11eaa49c43408e811dee4dc452a90ad203219645e952c1a07a05ac7408c07245142b62f99068a08b3f948038f9d1a3e347476f8eb7275e509c81e826f192e324482290ad1fca401c68f8d1d1dbe3adc9d7903d1db63b847aa86811dee30843a090190cb23a645d492c0a08b3a049388edb1dc23d543408ef71de21d0480c86590ebe1e4c74c93ab1dfe35fca37944ca15b3f9468f8d1d1dbe3adc9d7903d1cb6325c64890ad175240f46038c21183a440c6cb9352a15b3c0c7aa86811dee4dc49618e990cb2055485690189d6f401c71b9427207a0bfc64b8c911d6e3d543408ef7208a364c6d98db51dc24b349388e8117524dc47bc8e9914064d1c80c5045a00e38dc75b8f550d0241147f28e37246a3b7a822cee126e236f47f2942724e23a045d48ef71de238dc76f903d07fe0bfc68f8d1d192e32447bc8cdd208a3a6472790ab20de394c610875525ee3bfc0c992cca1af347c68e8a6316ba4dea7a5cdb3207a05ac1a89228a6e33f7464d8b9f193249c47528d45284e3a0477b8ff3192e32447a390191c5a51cc7accc01175240f440f90509c5b3f943d58ad11e2e350c1578e2d1a2a3d627a3cc01175240f440f8c971922255c7e18f4720a12f4e9b38e989d6f3f9476f8e5b246a3c0aa13cfe51dbe396c68f8d1d284e38dc75b8bd3275e4dc47f28ed725ba3fcc7a58f1719363adc76d9271173e32647528d451ede0a34a6990d709e64d8c3f88ec11cfa0d8400990291dae33b47635029a052453a9b1cfe51dae4b747f98f4b1e2e534c64d8eb71db649c45cf8c991d4a51846a253719e0648d66d9903d07fe347c68e8dbd06a242ac8388c491ca6393c6208fdb97fa39ca86bced725ba3dbc86b8ced1d8d435e7f28ed725ba3fcc7a58f1719b2534c64d8eb71db649c45cf8c991d4a351414690d717c21fc473d8fdb1a2a48d27edcfe519363adc76d9271173e32647528d451dae4b747f98f4b1e2e3364a69828d21ae2f841fe8e770fe2453c7ed8e7d00263b041b090291c5e0b5c7f28bd3284e3b7c9b8936320323f7494c8d42a6c73f9476f8e5b1da6325c6488ef725661a049b1501387fe03cc47b87e5209e3f147139012a9a73dbc1618ec6a1af3f9464d8eb71db649c45cf8c991d4a324476b8c97259a35dc68f8d1d25ba3b7c5e993af1b6a35141468ff31e963c5ca138e371ede40f413788df28c21adc76383fd1e6e3b0473e83e306c2004c9a18e19113a41ec86b8e15097a4642809ce45232948d67f28bd31fe63d2c78b8c9b1d6e3b6c9388b9f19323a946a28773246a389480954b19c6e40f41378c971922) (ReplayFast.packedGroup 6 0x3fc46a286b71dbe347c68e90d71fca3b041b08ed71fba345496e8f4b29a6331ca138e5b1d023b7c7b78e4725b2139c76352d99f3a49c476d903d1632325c64892d92199435e9d790d70e3a404c71793192891404e7b78ed72026139c763501387fa3dbc81e8ed720263b1aa36cea927fe4b5c6cf8df327564ebc9908d77092e3daca36907c98c3031463052d99c92395496c932097a73f9464d8f411932509c72d8b9f1fe235147a586b7198e3b5c7ee92dd1fe63dbc2ce8bd31fca326c7a08c99284e396c5cf8ff11a8a3d2c35b8cc71fba3a049388edb1dee3b7c81e89931a3e34746758ce718063864a598fe51e963b7c81e8b191a3e34746cf8df320624c82a59d43107fa39dca598d43101a2f1c3998c2720c12f4e78b94d31d6a3b041b08bd29cb7300472d87ab1752386481e881f20a1396e70c8fe51dae4b747f98f171e96396c76d8c011b2e3924977934113ee534c6698edf1ede40f41ff92c92642395475b8c01207a207c5d68a5520a13ade7ee8eb71fca396c76d92c926423b5c96e8ff31e2e3d2c71e8c011b2e3924977934113aa534c6699427207a207c64d8c99192e324499f82a90fe20ff479b9085228e3e1c4a78a35281e1e0c5d48ddb213e41447ee8ef71fe6255c71690189d6f35846d48bd320321c746de88f721552f4e68a8ed702ce40d42738ec6a5933f9476b92dd1fe63c5c7a58e5b1db630046cb8e4925de4d044fb94d31dee3b7c81e8b19103e347c68e8db7245a48ac6c881231ca6393c9648fdd17a6298468a8bf5209238bc5689489a632350a977d03d1632367c6f993210b3e48b29bccdad1aa5365e7f2903d16324b7476b8e5b1db6365c990859f1802347476f8d1f26f248b46cf934113ee36449158db71e96534c669881f0246394c72792c91fba2f4c5308be925de2fd4a2490489b2f3b5c96e8f4b29a6334c6008ef7207a207c6f99341170e0acc4fb92211c32365c5d68a5529123b0c82490191a86384403594829b2f3f744628f479a2a43329e6cba9076e4142a44c2b5207a207c5d69050a6833b5c96e8f4b29a6334c64d8c991cfa3aa48e64bd3a07a04b45d4911e9cb738647f28e5b1fe62f4c78b8ef726823d647178c01175240f440f8ceb19ca325c648948921721d4c7088a6b1cee520c6a15473992e3244a39534194aa2ea481e881f1802414272dcfdd1c3229547ac4bd397a6326c9388b9f19323a946a28ef71e9633ac6738ce51c32396c71783b7034e02c480c8d430b3a331c35b94b3034a21541598ec11cf64d0272dcc0f175240f440f905097a73f740d38e191eb13b1664b8c910c1e1c5c7624f4ba00e3f94a138ff31e963b849388e8117a63c5c6078e5b1c5e2ea481e881f192e32448288bdd1e2a20f46aa4e5ba00e3f947f98bd31e2e3d2c7709271284e3a045d48e5b1e063d54340903d103e325c64893cd200e3f9468f8d1d25ba3b7c7a393af1cb63d2c7818f550d023bdc7709271284e3a0475b8d96a79b40649e68ea722063c546bd8d54a33f4b0c74c4d979fca326c9388b9f19323a945d493031a8a3b5c76f8f6f19d2339476386c51b2e38940fd8fcf1d32467c1ba4d97975240f48818d971cda511a5e9d0071e963b8493894271d0230048038f4b1dc249c472d8f031eaa1a04a138e8117a6401c7f290ad25ba3dbc68f8d1d1dbe3d1c9d78e5b1e963c0c7aa86811dee3c6464d8ee124e22e7c64c8ea5284e3a045d48d451d6e4c0ca528f3b207a21541598e6b1e3a511ca438fce9e773cec76b8ceb19ce04d486480e51d8d3cee5688d4297a740644ab94a4a15b401c7a58ee124e2509c7408e2f294a401c7a58ee124e2509c6008e80a94b2ea481e881f1c324142802cdb5146e40129e6cf4b1cb63c0c7aa86811dee3adc6758ce919ca38942f983f31fba3a649e68f429e8f401c7a58ee124e2509c7408e5b1e063d543408f47200e3d2c7709271284e3a0472d8f031eaa1a04a5290071fca509c7a58ee124e23a047f990ad02ce3c5c4f18bd2a15b3f948038ed725ba3dbc7638f4b1dc249c472d8f031eaa1a0477b94271d023adc76f8ce919ca42b40688f1d1e76365c71281fb1dc542b68038fe51dae4b747b78ec71e963b8493894271d022ea472d8f031eaa1a0477b8eb71dbe3fcc81e82ff192e324485692cb287e4bdc78b92cd1cd253ac7fb830d1ef23a627fbcd151fee32e42739034a94b3f7452a8e191eb13d1e7a390189b2f326c9388b9f19323a946a2834f175240f464b8c91287e4bdc8478181259942b66758ce51c4a103c7a14f4b9fca3b7c68f8d1d1e963adc81e8fdb21593d2e9d78bfd1e954d561549220a58336f41a8840f24a93b8e7718e989fb730846128fdaa15b509c76b92dd1ede40f48568e3f258249c476d8f550d024cd476386c5203142b685693551b2d50166fe8ce919ca373ca0290e69b2f3f947ce8e491c8e509c76f8ff3207a2c6464b8c911b2e152c3a08f17074a529480c92ed1fc6509c6488bef17522ebc7a78ecb1d014bb69cb93ab259a3a0476d8c07264236ac976922c9b2f3e7481e816b192e324496093ab1b62365c9cb53559dae4b747b78ec7284e40f40b593551fca42b47238edf1fe6152c3a08f17074a252ca528ef7203239a45d89427207a325c64891032606511c2a191a321014d5699a92c124e23b6c7aa868120324d546ca8d9702d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd3c8ef54bf946a52fa9e2cbc927893ffe7118e431ffd528e61a94a2a4db25646678bcaa043385c81052bb986a4aea7fece131c863ff2800cc031c8640029cccccd07664e629fbcba927ed35966de81db1ac94e565ff9394a8cb2ecc6ba9464a73f37e4668939ea4cb361c93252499b0e49225dccbb924d93d065dc9260a4b3321c92c4bbb98f62eea961cc7b1c55396e60b8e309a7f3cf469f8ec69e1b3cf47868ec6a68f34fc34b538f9e1a1a5a7d8cad11f6146166f89184a6273d5498953cf981a4f3a733cccb1ccd4e765ff939ca6a72ff49a94c0998124e3a797ce1d1e5d480e42292029fa7335c7e94f5b98163d6a9abccd726ad4b7e68c92de9ddf01ac7775481999a52027e3ccd11f8d47a66bb91e8a6071ccc9e453a798064e9a9aec0c526b93f0e6008fc29d27334c74953cd981e4f32a2fc68f28bd4f0e6be93c29a3b331c8e750df975a437a761cbad1d852fa66698be8a58f30c496353c1885a4f028d0c48f23414ca66639328a57b30a495e4e8599a23a12991cbff264535366679440a5ef2ea497b500f908a403a973cc0525cd4a36711928ca503333c9404d33a6961d7c4648d331976344417390cf0c9a27dc8a78ef31a3d34ce9a58dfd0ebe2324a398d331f4233346a64d1f8c563eda699c8c9048e07848688d331f6d51ce4648b010c56434475e8fb6a9131ccc7e55341907a443a9f0d3e1213d4ec69d88e5c9daf32146438f049fe749c434b8e571e19520ea6993d71eaa3c0aa69cbbd1eaa3c0c7c74f3d9ede4b749a5ce19269532be65786989d8b187464b4f4b9b5e06cc7514ea5a2aa3b2c64592069933322c765533f998e37b499f4c9b9d763cdc68a8cc7219a26e49085077866a41da7accdaf215540f66d79224992f2cac5f04cfb9b0a33ea631caab1ca53b562b09076a7b7059c9ed4ee1a44a02e47e852cfa40e3a6a9d6cf83119221149d652c1985e4b02901ce091a264c729d2d39b274a480a7aed39b1c9a480c99c8f5d1e894cf69cd92029fcb4cf47f254afa73652baa50d39b29414e0e9c18fe49f3b3e74967532fa7364cba8abcf171fc94abe9578fe49fc73f8c8ab4c9da7363272875d39b21d5464e9cd9192a40f3e749035007a00e3b82690d39b1a4143ee9cd90faa1ff4e6c87f50fda73643f28cbd39b232d45469cd9150a1df4e6c8774f899fc63e228a4d39b229149c69cd8e4c9d973f8c7654edf9dbe3f925e9d39b0b65509e6d58c0524514c267f28f4526123dfa72acfe51dbe395478b8d511a794e6e9cd942697f32e2c5fc545f975236b4a2f5427a84e2f4c3408f551db649c47408ed518c63ea46058c97192252345d4903d1eb2325c5e986811eaa3b6c648942724e2318c64d8b9f19323a946a28f4b0d6e331c9ff8f37025638f48404f59a59a36b49ce4c63a84e2f4c3408f551db649c47408c631c5e38647ac4c6399222f4c3408f551db6325c63192cd284e2f4c3408f551db649c47408ec5175240f497b8d83103e325c6488c0126d642e478a88ef1aaa3044612911e98c7318c7a58ccf19362f4c3408f551db649c45cf8c991d4a3514a138e811e7a534ca418fe517a61a047aa8edb24e2509c7408ff31dae1eac78b54839c322f4c3408f551db649c4a138f591d01534e35b93ff07fa39dca699483268238647ac5341a682049c19f9014a683350c77582b523fd534e7f2942717a61a047aa8edb24e23a046008c631fe640f440f8f3d1e2e38647ac93cd034e405276bcc631e9637cca138bd30d023d5476d92711d024b7476b8f3d29a64d0468a89f712ae2b44a448eea98c73d2c6678c9b17a61a047aa8edb24e22e7c64c8ea51a8a3b5c96e8f6f18c651cc35b8bcb1d8d51ce7178bd30d023d5476d9271284e3a0470c8f5898c73f947a58df3199e326c5e986811eaa3b6c9388b9f19323a946a2859d284e3a045d48ff3207a3cf464b8c911c4a4bdc9668c6317a61a047aa8edb284e49c47408e2f1c323d62631cc6317a61a047aa8edb284e49c4740947314aa3d62631cc6328e6473c8ff8f5907fa1eac5688e771e2e350ca41c2af29052f4e7f28bd317623b7c81e8d1f1a3a4c0c9d793471fca3e7468f8d1d1dbe4c0c9d78ef7207a2f4ca138e5b25863a647408ef104de325c6488f4114061a7c9d58eff28de35dca344f419fca3e747a58c9b1e823264a138e5b173e3fc46a2859d1a3e347476f9303275e3bdc81e8bd317623a049388edb1de21dd464b8c911fce103c5e94fe7a20636046c58d931aee35ec9d58e9b1bf2481c7f38f4b198e53027f3c94f213e38543c18b271ac23bfc43b8fe6a68f40642f993471b3635927f3c8dd1fcd4c0e7ce8ef7207a2f4ca138e5b25863a645d88c9b1e8232645cf8ff11a8a3a047a58c9719224c0c8d68f9d1bf62ec46ea903d19d2339464c8c9719223e8c9a393ab1b02362c51a81551dca42828d6d019235a271432c859d1bf633a46728dcf280a439c637921513b946b69d58d77081e440a90acf3724293b964ee85431e6e3b9484f8c6f0f064ffc9328cb723592f4e7f28edf1fe6347c68e8bd3203251b478b81371f2951b67f28f9d1dae2f4c80c8c9b1e823264a138e5b173e3fc46a28f4b0d6e331c74092711db64b7476f903d163209bc68f8d1d192e3244a69946d1fca3b041b08ed71fba345496e8f4b29a62f4c80c8c9b1e823264a138e5b173e) (q (ReplayFast.packedGroup 6 0x3b9e7a28f0c9c0b4dc46638f451d6a295c7864efda696537c73484711de23f347759371267e2ffc6db91ff1dee1a047aa8edb1dbe39c47a7929926c64bcc77e93291b3e37ec6fc8d8527ea48b41bf857b124a3f5c8f58f091da63ac45f892cd2886503c5d58d75217235cc4778c251fd93bf67a28f0c97e34d2c5f84f09a4124b4c72e9236a5e74d2c73484711de23bdc3408f551db6145c93dc48f281d4a66663857f0f0e31fc81986151d694d8e9a58f4f1cd211c47788ef70d023d5476d8e81294a39b464791a6a6e33d149c2c1b91e193f369a58e6908e23bc477b86811eaa3b6c7e6938529624dc4a07936306fe3f5ca56502985863c329b1c51725164e1a9b8cfcd270a52c42478fd92827123c5d58edf28264dfc7a850099e1a18ac7bf4f5196921e7c5ff8db7255e48b491590091ea13f661bf8fd728254a2e9bf8edea9634d2c73484711de23bdc3408f551db6482c86e8e81294a39b4a27cc9526d235129c2cf45270a455c09b944f1e8a4e148ab813706fe52c46148dc10fca412aa58cf45270a455c5ff8edf1a8204dc1bf91fb02be4abc7b8846b184e4132a27ce19289d48ce1bf91fb0af63b7c6a08bff1b6e30a482683491b0a37045fb8bdb22cd513e9a58edf1a822ffc6db8e6908e23bc477b86811eaa3b6c2e0922d270e48ac6ca8d91281e04b40d8812328da393c614904d156a459c5ed8feca6a30c749c35385a69639a42388ef129be47fc63f8fcd1c52388c77b86811dbe170468a8773270a0d843268ec11ce2468c7a791411cf64514799931326a238f4a2792c313ea192c2c79232a6a351b49a58e6908e23bc48ff87731a2a31fc71190e11dee1a047aa8edb1dbe38f49bf94931d4646fc054944f1eae43b496188b726a2192aa27c0af217a050c7415385a69639a42388ef129be47fc3b98d1518fe332c7e68e2917fe438477b86811eaa3b6c76f937f270a4d2c76f937f1cd211c47788ef70d023d5476d920b0b82397497093b124120a4499d87f1262609249169155124a2ae46ba944ea70b532ca49938528da52c40918e391a4e1c449159399204e46fc876861701524152a58d34b1cd211c47788ef70d023d5476d949325a63b7c9bf8bff0b8251b4091922b124a46fc8f880a9296236bc9898fa7201e1fc2a58d34b28da39a42388ef123fe345471490e11dee1a047aa8edb1dbe1704a588d151dbe17048a08e7b201e192c7d392c30e3a4c6471f8dbd215552c62fb94b11c6e2ae438e8617259a3e9c81392ef1c1a211494554b1a1c239a423894b126323d5c8768fd8a70b3b7c9bf85c11efe0b9c81a92ef1f4e36bc916938523e224929c2cedf0b823dfc72782e7206a38fc9778fa70e3a4e12a58cedf0b8238fc9778fa726cf36f485554dfa6963bd475794972481407e44e8f451dbe407c6658e6908e23bc48ff8d1521a6139c7864fcda6962ffc7a28e6908e23bc477b86811eaa3b6c76f85c1191e32345e79237228e503c72e87f1139648247e69157262633c471f92ef1f4e4fd4912815f124a46fc8f880a929be291c6de90aaa9bf4abc18e871d20aa41fc8558c4529bd3f3609b8edf1a822ffc7e6837f23f616f47cb4fcda69639a42388ef11dee1a047aa8edb179e503c4e58bff1c3248aa7cbcc2720bd33c69a58e6908e23bc467891ff246e39749048c8f191a451c3f88ef70d023d5476d8bcf281e47346a28bff2416437476f85c1262648d4717877326d222f4a558f97271148d64fb8f4529023c325f8cc8f191a469a7a7d34b192a324c8d35451908a51425f7ce431dbe025c98452ed907a22f47894cb9a722509a7fbc8ef184a447aa75cd7b05224e8a734cf45255e4cf2a69cf0324123974a69923727ad50fe6a98ee3a2aa48da77dd34b200e4c9ca41933d1df61a02a43d34b25653cee9a58ef6a94b4ec47404f199da2356c93850ada2ae4d1c6ad92709cdb324c6468edd9dba4ec2a23c7db034a2eec8634e2d987a3dfc76f5175a69624b468a8a3d0a22493475d91dd205633f48ba4c37973e2e7461b831d05224422a69cf0329a6482464a8c931cba49026edd34b0fe20ff48a58f8718f23b5c8a3540fa4f248dc6aa8f15299732546499240a2272bd4889539182d64abc9c894cb14254a969528ea8a7234e447f5892502462ffc70c922aa72305ac9578feb124a284c7b89391188603646738e19270d4e4670c816b1fd624949578a132722339ca6593869d6f482472e8e80a5932ea4740539197fe05ac9578a131ee23b7c7f591f505224dfc9c88d951b2644cc5fa9116a5df3d142618f0c9b2f45547404bc7a96a4822818ccd31d5152ce66690cc987f365461f922499cf05ac9578b9d14262e7c8be4ceb9bfa37eca24d1531e064822809c4c328e54b6614d8e091bfa0dbca0c4ced9e8a33b478650d7962634caa36cd1b1e923b7a65bcfc31d0148567478eb498df30d466e8f452679439e6098c190b4150169d2937b986a30dc9bd4ee589ce2d4c8e84ce59c6e26ec7e7830d1d3133a660383511b6648a2a3ec68b28f946b6689818f19ae40aa7f3ce090fde344c7008867210e42243af8d0511ca483486890f3048e321c9315305a28239ec961890aa93f2774184949e9e7b3cf49828d3d25264cf26bec8831afa3d926b5c30d1ad54b3e5e18bc9259d51a666484e722a2344c0c790cca8df3df475853ab96a6) (ReplayFast.packedGroup 6 0x3b7c2e090b51d663ac46de8f0d0f5a407c9a58f451cd211c47788ef70d02193c7848ed3216a3ac478687ad1b7a3acc80b82d72962300470c8f551bea332466d94df23fe4abc61e8e2d14c634649c487ab08d63aac6138ab50d2646f492f91b919d23894a698dd5198a1eb40058b871e6e407499f8e8919fe1efc8574cc5a442349c6628c0125c6476a662c2c71dae43ac63c8c7b18ea331443a8244a7131eb47a2864f1bea332476f91572612139c910800b170e0fbc8ec901d1c963b5c8c9501fa8da3d2472781d316ba407c9a58c2d180239a42388ef11dee1a047aa8edb0f56417c55a869322ce46e406c9389281d407e8ab8bef2442002c5c391d9203a392c76b8dc6a48f1f846778f939906321c8a650b5a6963d1485a915717de39a42388ef129be47fc68a8da91bea332477b86811eaa36f478684e71f26298c577908b142e47d4a4a94d3058642f69948e8f21993e4e73484711de2537c8ff8f45216a455c68a8da9202e0b5ca588e191bea438476f85c128da3d247278f9316ba38bc0b383b31dd63d5c38e89012156410c8dc8580a16b4d2c6d48e47202e0b5ca588c011e8a537c8708e6908e23bc477b86811eaa3b7c9e587ab1f2e023c7f591f1292a534c7868dbd14ae422c8558e450e6e2bbc38e8e9f1e923bac2a481d326e23534979cec121f1474e8f8808ea3b7476c8e982450fee1b9c9614fcd9cd211c476f85c11b7a37147d38155204d3d1e7a391569dcf059ca404d5d970e407400591d919920aa43d68d5d1abd405e9a58e6908e23bc477b86811eaa405ca698cf1246e426c64594df23fe4abc3ab80d32505405e9a58e6908e23bc467892372136323c64690170e9e0ff47738f4514ae3c32773cd4d0eae4a040698dc899e34d2c73484711de23bdc3408f5519e2534c77387f11f9a323c64691469f9b4d2c73484711de2537c77b86811eaa33c4a698ee71e6e04ac3f8933b1f9a3bac71192f30f0e2cac85a52f3a69639a42388ef129be47fc7a28ef70d023d5467894d31dce3b041b0928b09ca3cdc09587f126763f34775937117fe388c8708edb1dbe1704979934b1cd211c477894df23fe3d1477b86811eaa33c4a698ee71d820d8494587f11e663b4c73e801309ca3cdc095894f07fa3e1c99d8e7b2282331c7e68eeb17fe388c8708edb1dbe17042bf8c7f2066386463b86150a4202bc8c98f572586321c85e934b190a320c73484711de23bdc3408edf0b8237e476b909f1d6238dc3af8b3b1406368c9918fa71d3e409c4928dbf10ee47c483750bda59a42f46d69247203e0dfc492915723f647ac8f8880d26d24d2c73484711de23bac9b890e11dee1a047a28dfb0ace3b5c797908f1d620c3478690270a9235e474f92ff28714da67d389e3209a40445fd9027061a27d2923ce17248d4bcea5892f326d24d2c9798e6908e23bc4a6f91ff1e8a3bdc3408f5519e2534c7738ec1251613947e68eeb26e2438476f85c126920dfc49291fb1fae47ac9c1925d26963d1473484711de2537c8ff8ef70d023d5467894d31dce3b0494592f326920dfc7eb90e11f9a3bac8fd9383124a47ac5ff8fb106c213949b88e6908e23bc48ff90e11e8a0c3481b8f0d290227848ab8f57101a278c613904c9f63409c1938d7925e149767d3925d26e239a47a28d7925e238dc4ae908f1d3e1524786525da04e0c3432c9092a6d34b349b4902724ba3ec47ab8f351c6e1d7c7d38daf1b7e48b449291f12156278c786948122ad3cd67a28f351e193ec656889011f624bcc8214fb1a6964bcc73484711de23bdc3408f5525163b6c40991b1270e503c5d58f50a4bb4bcc73484711de2537c8ff8f4525163f3477590e1173a4abc71781670b72455c7ab890124ba1a4c3b293831ef63ec43cf525da6964bcc5ff8e6908e23bc477b86811eaa3b6c8dc91bf20924e1c5d5940ea6d30c345019081142a424a92bd1c324ad4a660ff8ee90afe3d14a408f0c9953332c6544efda69639a42388ef11dee1a047aa8edb24164b348aa94caa5d7309c7ff4cf1a69636aca6f8e6908e23bc47e68eeb17fe4e448ff8f451dee1a047aa8edb1dbe1704a138f7d244e3c3471f854b1c3602e41a891571f4e33346788d1502ce139ca4083610c9a27dc7a791411cf63ccc9d892eb1da63a047588c7f1be223948e889e1258627d408c920328e63dfa773d34b29be39a42388ef11f9a3bac8ff8ef70d023d5476d920b21ba4dc499f8ee7191e32345e78c8b246e3bf46a29147281e3c244928b8f1da647ac94c8eb126d24bcc7028b2b2886455277ed34b1e8a3b7c67891571a8248dc72e92091da639a42388ef11dee1a047aa8edb179e503c4e58c8f191a451c3f88bff264648947588dab267e534a773d34b1cd211c477894df23fe4a2c7e68eeb26e24cfc77b86811eaa3b6c7738bd129964ceca078e5d171e482494c8ed329623ac4991837f0af63f5c5d592f317fe36dc85c88ef1b0635ec6b98c251fd93b9e9a594df1cd211c47788fcd1dd64dc46638ef70d023d5476d93b11dce295c9948eb51bf21e1c9668e810d1e4d2c73484711de2537c8ff8efd06c24a2c7a28ef70d023f347759371267e3c247698eb1264624948f5837f1fae47ec6638bff21c23d5476d8edf0b82295c9948eb51bf637e43c38fa7259a52c4a219383281e52045d591572172309c4f185c92099))) (q (q (ReplayFast.packedGroup 6 0x33b480b90b51dfa46f46e08fa71b6a2d7404a90ab23e250a481491569d13534c6d892e31fd647d4a148a1722ae4bbc7d38dbb1d113ece0b2881d25c6534c8de8dc11f4e36d47445439a566426c7699309a9964b4aa58c5c11dbe3cbc7278dc129621c6455a934b19da17047a28edf1e5e393c73484711de2537c8ff8f7f1dee1a047aa930929a637cca1c915728522e748bb8f7b22f210b46149017216a3bf467890e11db64abc8b380d9281e4b845e89303283e3d5c0578f451cd211c4778926f1e1a295c7e387e51dd552c69a585c11e8a3b7c7978e4f1cd211c477894df23fe3dfc77b86811eaa4c24a698df32872455c2168c29180633b4664901721c2417c2de87ab0e663baca588f571e1a1e1c63f80af14ae4b6aa14cc031b0a50a2984cf450b823b7c7978e4f1efe33b480b90b51dfa39a42388ef129be47fc5f58bfd1b624b8c0b28feb23ea285c6e0942922ae50e46fb8fa71d132d7404a90aaa6cf1dcca4054299b8230b492f808f1b7210b48268349174a4482797d34b19da405c85a8efd1cd211c47788ef70d023d54a368f2f29a62ff46d892e31fd647d40478a1728524d2c73484711de23bdc3408f55202e42d477e8ced1e5e534c97191f5142e36c4a368edf0b8237dc7d3809514c64d9aa14d31d26963d1473484711de23bdc3408f55202e42d477e8ced1e5e534c9718feb011e284c5fe94df23fe51b495794291d12455c2358c2727c64132a14d34b1e8a39a42388ef129be47fc85a8ef70d023d5479794d3285231fc5fe8d191a3633b480b8efd1992438476d8edf02963c247699309269636c45fe946d199239a42388ef11dee1a042358c271f66488475994950b9a491a984d1572612488470c8eb3292a1dcc8d691f51fce3d14a368cc919b639a42388edf0b82379c6918e0f1c1248848138fa70b8a46ac601846b0d7e309c8e99010a35746ac8ab836123593f9e32686c124b6510c388940f204e35d40879434a63b3d1476f85c126d23e9c977915708d6309c8bac5cd20994da604a8a631b7a42aa971cdb117fa48a2a1acdb1286a48a2923cfeb011e41327d9cc271dbe1704724869b209a3e9c0478dbd012a3eca6ebcdd7248d50a69a590171dfa33c473484711de2537c8ff8ef70d023d5476d92af29624a0c5e8942f281d3cbea6f8ced202e42d477e8f451e5e3c34821cdf31e8a51b473484711de247fc82182c32851410e9949157180611ac6138e6908e23bc476f85c1237a06e47d38eeb1b6a36f435f849723a642aa797d34b1be6375473484711de2537c8ff8d19202e42d477e8cc919b633c477b86811eaa3b6c95787f11e6e4cec00593b1283e31fc8a58c790b8a43ac9108c83190e348c87951d3a3a64132676d34b1cd211c477894df23fe3d1477b86811eaa3b7c676934b1c7e3d1473484711de23bdc3408f551dbe170479794d31be650e48ab89e31f4e3314996800b1e6e410a676cf7f19da4b8c786936929a533b69a58e3f216a332480b8cf11cd211c477894df23fe3d1477b86811eaa3b7c95785c11a3634646768f0d26d2534c2a5874106a2455c9848eeb1f4e45d480f84e7249a059c6fb83d10fde4334388931d1fa63f9c844864d048e1e4c0cf8521197a342c8a08e7b1cee40b49418ffd21865162821d3291e1950e668a8bef1f213cbe71f8f451dbe17042a591571a2a2fbc7c88df706a23e9aa2cc19719374b0c4fa5369a69638fc80b90b51dfa33246788e6908e23bc4a6f91ff1e8a3bdc3408f551db63b7c95785c11be650a49948a5722ae1fc479b813713c64cec0058eeb1f4e4ec4662941f244214847e354299be634646648bef1d1250a491050b5a696332473484711de2537c8ff8f451dee1a047aa8edf1bea42d471f93691c7e37d46648e6908e23bc48ff8f45193638fc6fa8cc91cd211c47788f451dbe170409b89e31dd63e9c595875f17c23cdc00587ef1e1a331499694191c123dfa64dd1571a2a2fbca1492211936002a9b4d4d30a96455c68a8bef1f223dfc7449221118a43344fb8ef325c638fc73484711de23b7c2e0874106a23bac9b48fa6a16b4d2c80b82d7296230047a28e191bea39a42388ef11dee1a047aa8edf0b8242d47d3945922ae1eac797934b1e8a405c16b94b128b2455c3d585c11dbe42d47d38c011c3237d473484711de23bdc3408f5528da17347cb94391e6e410ca6991bd26523c32a1cd34b202e0b5ca588c011e8a51648ab87ab28da17347cb91fb066a023c7f585c11dbe42d47d38e090d3639a42388ef129be47fc68c8e190c9e3c247698df51992438477b86811eaa002c3f7924d244238e438882a9189a409ca378e370c2e534c84389c51dd53cbe7bf8e4f0e3e4cb4216800b1f2e3cdc82194d3237a4ca478653698ebe421a971cedf0b8238241a88fa69d13407c0055429918a1094a1490cc998b3b7c38f869b1efd410e34991b9011e3fac600923d10be410a8decf452713299c78654598b823b7c85a8fa7202e0b5ca588c011c3237d473484711de2537c8ff90e11a2a2fbc9778f911efe3d24704901f0fde493484490871c721c444668e370ebe409c74f8eeb0206255ca2c907917ea1cac7e6898b24d1407e5f78d1519923d1475d90cd09ce3c327c8ccc905ce4cb47c890cca16b4d2c80b82d729623d1470c864f1e123b4c6fa8cc91cd211c47788ef70d02) (ReplayFast.packedGroup 6 0x2fb43f290f1176a4802676d34b1db233c42538bd11e8a39a42388edf0b823dfc727806518521a646598bed1a663e5c8268e2f101a3c34315919518d602ec8198f5721c233b2656ccad233134ce6c18b9f173a4abc38c8ab522fa2ebc7f654919e8a3b7ca4887b11c823b84885948b1bf633c48de8cc71d520ff476c8f451a5e455c7768edf1a8239f46ea8bff1cd211c47788e0128da43c40918bb5240234cc1bf91fb0b7a3e5aa48cf7f03a63c32699cbff1c3248aa5dad34b176a3d1476f8ee1221634bc8ab8d4117fe39a42388ef118fe34cc7758cec9a672ffc5e88b9f173a4abc3f28d33076e52448848d7b220d34ce9a58edf1a822ffc73484711de23bdc3408f551db63a049708d7b1c3248ac6b9837e9ddb3b7c6a08cc719e21adc5ff8db7094e2f446c18b9f173a4abc5fd8cb519561a64720904d0e322ad4349917d237e2ebc7f6812d1c3248aa676d30b1acd34be67891bd198e37ec75483fd1db21adc2538edf1ea232d46898f731efd3d46a288cf1237a331c6fd8ea91d820d847a290cd09ce3c32a45d34b1dc2442c6638cf11cd211c47788f451dbe170471f948b1da63a5479f91ff1dd604dc8ab8d1511ee3e9c96b8ec106c2514486684e71e19522e7708bd11cd211c477892091e26522c7758d7b175e39745ff8edf26fe0a447a8940b22a609246978e80a9174d2c7708bd11e2635ec9048e3f22163b7ca458ced26962ffc76f937f261533b66b3937f0522502c1249152a9174d2c79f92091cba2ffc73484711de23cac900948b19e22f447a28f131af62ebc66386b717fe129c7348471173a4abca30828d18fe0ff473e82490026397c98d928b1d0640cc6d6922d22ae38bc3d38ca702be4f3c7ab80d9232245dc8bc880d1ee2389c7bd8ceca9173a04945930aa8a3514476f540b9572502c8924ced916e40ea885d34b17a2442c67690b51e26522c5e890b51e2635ec5d792091dda39a42388ef11dd634cc740824922a64c6c6d6901706fe24946b991eb13864bc2a45cf3f29163a82676d34b17fe39a42388ef11dee1a047aa8ced1cba4824a138f0299db4d2c8858bff17a239a42388ef11dee1a047aa8ced1e7e3baca138f0324123c4ca128dad22a60924740848f1fb2504aa12cbd11e264824a128d3304923a02a12d1532636405c49291eb284933b65ff93911d4236ac91450b5a69639a42388ef11dee1a047aa8ed31e063a543a08eeb1e7d3bb69a58e6908e23bc477b86811eaa3974a4b92091dd61d04781501797fe3b7c9bf922c9a67123c7ec9412a84f4e446d59228a217442c9a5939117a239a42388ef11dee1a047aa94271e06355c9048f131d2a3cfc87091ff05223b7c9bf8cf11af62ebc72e9391284e2ffc2538f451a6639a42388f451c5e059c2bf91571d023e5c9ac8faa9a6734cc72e8cf1202e3d445d78bff1b6e360c85c88ef14c248ac1bf8c2717ed405e740868b18fe32a45c78e7b202e35ec5d78edf0b820dfc2bd92331ae645947278e251c7234643fb5017a69209248a94d33a2ae34cc1bf89251ae647ac7129017199a33c47a292ef28724bc47868e3729023bb47e75017a02e170476f8fa7012a4bc280bd1530302165480b8f0c9a672ffc76f85c1245a48ac9a48daf0246454c7d38f4925de34ca80bc34f16a6219c80b5439a6964bbc73484711de23bdc3408f551dbe454c675875f1a66480c7bf4f51975e3d42885d34b17a23d1473484711de23bdc3408f551dbe442c9a58bd11cd211c4778943926963d142a591571c7e4e445e88cf11dbe17040b38f7d216a4d2c7a2854b22ae059c6d58e3f17fe4e446788e6908e23bc477b86811dbe17049138f7d1e1a0d441a794811f4e19344fb8f1d1dca02e46b5862b11ca409c7bf8eb11afe403c7698e391e260a445d78c56a16b3c348708351069e520479f8fa713ee3b244728ee4a87347fc79f8e951da6522c789510b9e06355c9048f131d2a39745d78f3f21c247fc88581670afe455c7408d41091e3d447d5510b97a233c47a2910b1af62ebc5cd8dad156230848b1857b10c220a45f1943aa217454c0c0910b1e193d4640991b11ea1442e678834f1c7e129c7a28edf0b8216549f28247123a520484791570ebe278c7d35017a9023ba4874548b9af62ebc6d58bff272236dc6c1922704563074610948a9dc34d2c6788c5b18b23d1473484711de23bdc340941125a643ac8ff8ed31d764acc5ff8ee1202e4d2c7708cf118b2316c8758f3725a63b4c73484711de23bdc3408f551db61adc6639461267e3ad49ff94a51d6216749668ba91f5e442a80bd483202e152c8ab87411dd6059ca408f0c9dc34d2c5ff8cf118b2316c8758f371cd211c477894111dee1a047aa8edb173e3b7c5ce92af0b8238fc770892523d6405ca4186b7198e46f49b893ff1f4e3bac9668daf092e35dc9788fb515622f4a770d34b17fe4e4473484711de24a2c77b86811dc24d2c6788e6908e23bc477b868125a63b4c62c8c5b21d64a2c9918eb107763cdc7aa8edb198e37b49ff8e85259a529434793489dc3520c6d58ee0a02f4e446d5922899e34d2c73484711de233c480b94392696405c73484711de23bdc3408f551dbe170485a8efd19da3cbc72794b11f664d2ca588f450b823b7c7978e4f19da405c85a8efd1cd211c47788ef70d023d5474494b11e8a3b7c79785c11c9e)) (q (ReplayFast.packedGroup 6 0x4fac72f92ed29224d143cf881322ee46d47bd8fe5298e48d43af91571f4e309c9f189e320bd52467a28e2f0f5648d48ab53eba696501c7408ba91d2a3b4c7c78e6908e24abc70b8faf27d5442e9a58cf10b3a331c46f92da9c0b35dc1b18e5e976f2ea45fe8813169251dc8d791631b1e2eda770d34b19e2360c7a28e6908e23bc477b8edf0b823b845e884a71c0a33c477084a71e8a442c35b8cc729224dc42ce8eb507fa48cc9b88cc719e21adc2ce8eb507fa129c7a2845127ca3c32919d2330b2a4f947865233a4663b84885949126e2331c67886b70b3a3ad479b87ef1d820ff43f88dd517fe2f445cf8c5b1e8a3b7c5ce92af0b82498c80b8d4126963b84885949126e2331c67886b70b3a3ad473e80131d820d841fe8ed917fe129c73484711de23b7ca458cf122164dc466386b70b3a3ad41fe8ec106c23d1461e8e2d1e1a344c8c784a7069e4f942738237232a43344229242a9173d24032948b176a0b9c8ff8699261632cc6b384f328f935068ab8d4113c63e9c6fd91f31c5a048c2358ea31c0238240af837f236245348be91fb1b0248345d78659214e391481f8c37279e190c60e9060a3e733c47a28edf1e923c341a781d30c5643e2702cfd525663ea484d90e11da63c4c6088d7b1c0a3b241d883bb08a247cc740943b1bde44545e88ed31e2633c422883bb1af62ebc2538c0119e23f843f2916302ca2d249838d570e8248f442f89572081445677591150302355c786834f27ca43a4a0a8a4923c2361c85793e111ca3f347d38ce91b6647d4893543b9c0a3d1476491f31d0233c42288bd11da63c4c6bd8baf1cd211c477884a717363b7c2e08e5f1bd250bc6ab91151dd650cc3f29163169220a49e6943b22ae36d46975307998e28d498351159bda331c67883bb1e8a1674a1883fd27ca3c328f9ccf108a239a42388ef123fe129c7a282491cbe47cc6788bd11e8a3b4c7898d7b175e129c78687e522c6059488a8cf10fca458c414886117363d1465791571c3204dc6138fef287544566ab874125c547ce775868b25161fa49f28f0c9c0b2f447698f131af62ebc73484711de247fc8708e051dd647cc88a8cf10b2a39a42388ef11dd6438425386b7198e28d49ff83fd232209247f08e80a22b355c3f294dca3e733c45e88f451da63c4c6bd8baf1822129c6c192af1cbe369c78687e522c647cc88394dd220a24fc55a8d57222a3a046579157180604dc6139269224236346e0812d069208ac6a78f71189241327f0ccf11cd211c47a28f0d01761f947ab916316923f82657c28d05863a0c732ce6528c144565e891151e2534be6978fa69c0b381472f8e051b4e2f447a28ed31e2633c4786834f16a632bca3f8b53199a059c68a84e7206a0d847608e7125163a04a1792eb1aad51fe8ab8c03184e51fc9a58cf117a23c4c6bd8baf1822129c6c18cc70b3a531475a8ca907fa3a048c88de91c2a430453286c1236e3f5c47792e8a8ff355c7be854b1fd6023c0b28a1317a23b4c7898baf1822360c9578c03184e3fb41a493e320994bae2ce8eb4a5171a2c65452e99bd242e2657ccf11e8a3c345a9834f17a23b4c7898baf1822129c6c18e3f26e2219c67e8d5722ae2ff4971942f184e05947408fed19961a2c6548bed0fd23b6465791909c0b33c45e88f451da63c4c5d784a71cd211c476f85c1030216547028e3f26e2355ca4a81651fd6018c786834f27ca1b1443387e9123a3e9c8ab8ca91b7a309c740925f1f5638940fd92e921213816678859503022f447a28ed31e2635ec5d784a71cd211c4786834f27ca1fa41fe891d1c0a32a46ab8e8117fa3694a3b94dd1f56389481b52339dc2442ca489371198e33c435b859d1d6a39f40098ec106c20ff42538f4524664a2ca368d191e1a4f942288595202e4bac8ab816728fd4a2e9458bff1b6e2f447a28edf0b823dfc7278bb522ae30a469992b519da074c78652b597fe3b7c2e08fa7256a40f2919d34b1dc2442ca489371198e33c435b859d1d6a3b041b08bff17a23d1473484711de23b7c2e091ff1e7e3a547698f13052248cc8859371198e33c435b859d1d6a3cdc4a783fd1f0e3b7c2e08d9f1b5a36bc6d18e5f1f4e3b242ca875f07624f82919d23326963d14a36812319e22f4473484711de247fc79f8e951da63c4c6bd8baf05224dc466386b70b3a3ad43f88bff1dbe315c71c8eed27ea350480791569ddb4d2c7a28cf11cd211c477891ff17a23cfc74a8ed31e260a44a368bff204624948f88d7b02462ebc62b8e390af6057c9b88cc70d6e167475a87f11b6e360c76f85c11dda3e9c8079157184e3ffa919cf7f1c9e522c985922d1ace48cc8ab82e709e6433ca2892b4a5d7048c9755017a69639a42388ef11dee1a046d68da3178f2f1c8a94bb582ce34541739034a9174dfc76f4eeda8da36f477654918b823b7ca488fa71b5e4fd4a458ee117fe36dc5e88b9f173a4abc70c922d02be15ec492917d23e22ebc6bd9165176a35ec6c1946d1b7a3bb25dac0d91c9d4ad62e08edf1c9e2e7c5ce92af02be45f461680d925693bb68b5908b15de3d02699cbff1b6e04b40d88d33209952467a28ee1221634bc8ab8db717fe33c435b8cc7291646f46fd8ea907fa39f40098edf1a825244676946d08d6048c7008ed91dda37545e88e6908e23bc46138fff209a365455a8d3324be) (ReplayFast.packedGroup 6 0x3b7c5ce85c126fe536c6ef920927e20c749c3815f06fe45dc8bc91fb1ef64c0c9a58f451dbe4dfc73484711de2322c6ef93f1063a4e1c49291f12412536c8ff90e119e23bdc34085c102ce34548ed8e6908e23b7c2e0848b155e393c8138d7f03f64aea8edd1db1cd211c477891ff1a2a059c6668c8121c23d1476f8c3b1efe48d46bf81fb257548d6813830d0fee21d47748bb510ce3c328edce4f23b6409c786834f10ce3714a4092351dca193473e8e45201e4c4c9d48fa6a607455c9818f570b7204d47778c3b18523dfc9b8929926963d1476f937f06fe47ec614937117fe4e446db8cf11b0639a42388ef11dee1a047aa8349057a3c345fb8b53174a2e8c97392bb1e06409c663859d061a4d6a94cd04d13c63e9c786862b25313bbe76f937f063a4e1c1bf91fb237e057c4e58bff255e3dc4385846b227a39147778e3f184e4132777ccf1026a3d1494c8f0ca87320e474054278d8a3c3290ecf4510ce3c329add35b1d694dc69a58bff272239a42388ef11dee1a047aa8e3f26e2413478182bd1b563f4294cd34b19e239a42388ef11dee1a047aa8edf0b822d4c2f490f9184e3b04826854b13c63c0c96b8fa6a75326ec83751db990237441868e0f23b6527a6efd4db1cd211c477891ff190243845e78cf11cba377c9a58bcf2752322c7a28e6908e23bc477b86811eaa2ea42cf93f725324ea476f937f173e2e74957936b243a449294cd299198e33347819157284e3e3a94cc59f19e24fdc5d48bcf27523d1476f85c122a64a649a28e2f0f56455ca1c8fa71dde2d4c7864eef99e239a42388ad11eae04d41578f450f56455c68a81811dde3b7c9bf859f270e46c409e89cb19e214343d9911b1c0a385471f8ba129213bbe74f8b3b1dde3c3294cd34b0b3e33c49fb8ba9179e4ea476f937f17fe322c5cf8e6908e23bc477b86811eaa2e749578f8f22d23c0c2bd86b726e24ffc9158e7d14c252448244ddf9d02332c2bf947d2216004c78e87e91cee39a42388ef123fe15fc678868b11be3d1476f937f17fe43845cf8b9d255e35dc6d68185224a057c1bf8925236245dc8bc917d23f647ac8f88f7b1396377c9a581ff1dd22e3c73484711de247fc2bf8ccb1dbe345494c92b71c7e4c747a44ddfa2ae4c0c7ab81351bbe43847348471173a45dc7bd917926063d5c76f92af1c7e4c747a48f71130630a4861904d1c7624242e48f512235377e8478e3720f6377c7864f51930e3a7aa13c7ab2689536e9a58bcf27523b7c9bf8bff1cd211c477891ff19162e7c5ce92af1dd6536c5e793a91dbe4dfc5ff831d270e509c1bf91fb1e8a3b7c9bf8bff0b8244a4a3d8f5122ae1c74a104f5186fe47ec7a28edf26fe2ffc2e08e051f4e51ec7a89156a84f509c90493eb2816442aa6dd3f122d215ec892910b1752255ca6d540b9aee502a9f5cba9027a255c82051299e8a3b7c2e0813711ee455ca10cfa71ea334547a8547b8b7a3e5a91cd2af24724bd47b84e05924a47c46d78dbd2155509e9a58e6908e23bc477b86811eaa3c0c85a9426a21739748a983631d014aee2bd915f02be45c448992baa7533b7c9bf8b9f173a4abc40993a923624d427d7ccf119163ebc73484711de2442c77594071c0a3a046458e951da63e3c5d48c0128f638646714faf9d42331c35b8e6908e23bc48ff8e0522163baca038e811f5e4ffc79b894f1bf228d45d48e951da63e3c8708e1912ae3f0ca10879f1fae0cd4894907f0a1a0c5c74f93eb1ead50368138fc3281a2d229f5cb2715be0abc98351299e8a3b7c95785c127c6455c68a8f511f4e2d7453191289f5f4d2ca038e8117523a547698f8f1cd211c49578e5f1f5e507a702ccf121c239a42388ef123fe237c702910b1dd63d146458e951da63e3c65183631cbe2ae408492751d424fac0848ab907e647dc1f98edf0b8247ec6b98bf523124d2c6788f4528da51e48ab81370b7a40028c4ce4f1b864d2c5fa8cf11e8a4abc4898f8109fa2a6ca3c8ead27c6455a8fbc6c115221bec83e8fdf1b2a261c72d8f66a7d7409c9f591f723f646247128f0d195e455c09b8fe4a31337446788c8b1e8a332c46f83631cbe3a547698f8f021249d4750828d0d6e2ae464092af231233c476f85c11b3e36d47428fa70fe238348a18e6b2122428a8c4cfb50976462467888df199632047a292af1cfa004c741903322ae38bc601813729394626a3092171c7e378c8c48e832066455c7178c0329394fae6788edf1cd21704360907d28863f7c6cf8db51d92261c7428fa71d3e3cdc8de83411c1a29049f54fe58b7a41a2a4ecc27293942468548a411e414fae3f790a6a2174d2c7a28c8b1d2a3b4c7c794071cd211c477891ff190243846788edf173a4abc2e08f0d069e2d4c8858cf11e8a3c341a78c8b1d2a3b4c7c794071cd211c477891ff1902438476f85c117fa4fac5fe8c8b1d2a3b4c7c78ba92122364ca3b8e1919c542466458e951da63e3c5d48bb71c32338a9f5ce811996237c345857f2066004c78e8e0506c6397c6d893eb061a40dc8488e191c7e38dca1a53eba04e07ec6e293eb17ea3f946c18a65235e49a47be945a9fcb3ed471b83271cce1b147d353eb99e236c446f8ccb1e8a3c345a98e6908e23bc48ff90e103f653748b18ec910c248147da895d1d3d442e7508cc726e2167475a8ec11cfa442c7408c011752)))) (q (q (q (ReplayFast.packedGroup 6 0x319c7a28e951e7e43846bd94db1cd211c476f85c1236e407c9a58e6908e23bc477b86811e8a3b7c2e08db51b4e3e9c75890af11ca3c3280fd07d1c6e02540878fa7204e331470694191e193d260a58e809f2f4d2c74a8f3f21c233c46bd8baf29b6067c2538e6908e23bc477b86811dbe17040a58ca71d0246dc7cb8db51b4e3e9c7588cc5077642bc1a081291d3e3dfc7a48b591a32407c08193dd1c723fe405490749f2f33c47348f451f2e2d4c7864f97a1c211c4778907d289a430455c8e9f1c2a3bac47a90e8a36f30046bd8baf1822360c53286c11fae35cc85c8c2511de46da8d9d34b1e8a3ebca6d8bc5033e332473484711de23bdc3408f551db6482c76f85c10296488470c8e4917de33148ab8fa713c646cc6018ba90f563e5c34991b920a146ce74091551b6a02546bb89e320fa29948d98dbd2155317e9a58f451f5e536c5e2819f17a2332473484711de23b7c2e091ff1e7e3a5472f8ea11da63c4c62f8baf011a30049008f37001648847248bef198a455c7d387ab13c64d64828520199e239a42388ef1011a35dca6d8cc91dbe17047548d1d237a48047d38ab928664eca7d7d4db0c9e2f1280fd4db1e8a3b7c2e08a630b9a3e9c8ab92ef203d2f169a594db1cd211c47788ef70d023d545e28f3f1f5e4d2c73484711de22f1479f91ff29b633246788edf0b8237cc35b940d1e6e484474293ff242e347471f91bd1dd63e9c9a594db1c4639a42388ef11dee1a047aa8edb255e1c749f58d77283e36d472e93b127e22f3c7da84bb14ca21848f591b322c223648088b5d14c63dc2808c1091b6a40448558dbb24714fae9a5871d19e22e7c73484711de23bdc3408f551db6482c8a9931127e230044ab93eb00c647b43f29068a81b4d2c73484711de22f1479f94db19e2316c62c8f451dee1a047aa8edb24163b7c2e090eb179e034c3ab940d26963d140058cf118b2316c8758e6908e23bc45e28f3f23fe536c3ab8c8101a62f3c6f98dd51992388c66d8ef70d023d5476d8edf173a4abca0f8e5d24f248247699129191a323c7788ef70d024d7c86e90e1173e4b747cc8c8d191e32446648ef11dee1a046bb92dd0c1e4dac40f80631ed247ac34b942b1c9a3ac415b94410fe2499c8a34f999fe235147cc8c911c3223742f78e1f1992473c76084e507fa46042ce86b71aee3dbca15826f097621848f58f6922e2457c34b8e4d208e45e41378f690976237466486b71ede38947638bcb0b72492c7ab5179a2f228a418690271b8a3b1c7a68e371ece38c471a8f9f23224fec708911d1ead45e61378f69097645e48bb8f450d6e33247b78ec71ef63c3c5e58e2f02ce16e478b93c91ead3e6666491cf1cfa2e1c1fe918b1cee336c6ea8c810fe239ec8a0859d0d6e37cc6478eb11d663e649108ca3283a452ca1687b1077e28a4380864b229e38ac1a781b927ca430c8ca89e929a144a67759129295e2ae46bb94db1e8a3b7c2e08e4917de33148ab8fa7180651ec6da8ee1011d52be99692211efe1714a5790431e19503695191551d0230045d488bd281a39245f78cc522ae3e9c3d589e326b24d12a06ccf11752002c73484711de247fc64094db1be637548708cc919b63b7c996922119463dfc2e28d19295e493468e8e0f281a3baa7d7d4831e06482472e8fbd269639a42388ef123fe536c71192af1c2e034ca0f5359a6b23e5a5e2d4db19923d1476f85c11d2a3a847698df325a63e3c0698bc518023ebc79b800b1d2e51149b5881300c646d48f594431d920aa49108e4917de33148ab8fa70f56278c7cb4e979f7a536a7d7d34b1d2a3b4ca6d8ea11f1e2f149698faf19e21adc6f98cc91dbe170474b92112616505c8de8d7726d63e9c0318db5092e3b82985d34b1d42536c6788e951da64b4c0698faf0d6e501c6648e231cd211c477892af1d2e3474a0b941f24013b868f58fb4a9b74d2c76f94db1faa2ffc770937f26153b869a594db292e3b84740940b1aee0d8ca0b540ba6963b84a6d94971d023cfc74a8ed32412502c750910b2696536c7ea8edf26fe3b846458f3f1d2a3b4c7c793510af60dfc0af93911b622ff49148f7d1aee2e7c5f58c211ae62fcc930943d22d5502e9a594db1dc2322c6788363282e0a3473484711de24a7c46f8ccb28163b7c2e0938b012a043c7d392d11cfa004c8198fc1204e4d2c7708c8b29b63cfc74a8ed31f1e3f546788363282e3dac49291eb136236b46ea8dff1dbe17047198dd1229a4d2c7708c8b29b63cfc74a8ed31f1e3f546788363282e3dac2bd815f1b5a0a3473484711de24a7c46f8ccb1b6e360c76f85c11c3e37b47a08e8522d63cdc73e8da10fde004c8198e2f188a02547d391bd1bbd31169a594db1faa3b7c9bf8ee119163cfc74a8ed31f1e3dac8df80a90af645840af89b1179e48e46229054a29b3b242f7907b012a3e9c6fd92d11c1a49643f84fc19e5615fc7e0538ba696536c7ea8edf26fe3b846458f3f1d2a3b4c7c78cf106c6505c7b591bf015224948f589b11b5a0a3473484711de24a7c46f8ccb20f617bc5f28ec920fe37b4717938b1d09496692c914c9bbf38dc5ac90a706823a7aa05d34b1dc2322ca6d8f3f1d2a3b4c7c78fd517fe525c76f937f063a4c2c74083632816505aa6dd34b1dc239a42388ef11dee3ebc7d4934b17fe39a42388ef123fe43846458cf11e8a) (ReplayFast.packedGroup 6 0x44fe7ea8ccf1d521fc479b913f228639ac00583e31e424884655941110fa328c64f90bf29b64f748548cf91c0d3bf65e28c2b1cd211c477894df1dd6215c2f99001011e47b48345295978a39a42388ef1252a3bf4a6f85f31dd53bf63f78bc5185651b473484711de22ec494a94df26563bac77e88571aee441a94ac7ef1e6e46f496b4cf1978a30ac73484711de23bdc3408f551e06355c9048e951762454c79f8d771dd6215c2f99107a00246d48834bd59cd211c47788df71bf64acc6ab52e3811a45f2a14cdfb1cd211c477887ef000e17dc79b8f611f4a3ccc76992b3199e353421292209f4b1fbc79b8f451f4a3c3283bcbc5185639a42388e370cb21e4c8138e9f0b9a1acc9d38561020647ec83b51c19cd211c47788ef70d023d54a698d771bee3c0c9048e5d178a2ec4a138c2b210e1fbc78891c10d263b3471781a7211e1a2c74054279e8a509aa0bd46d178a30ac7ff8feb1cd211c47789417237a355ca1492b2a82f3faca0b92e31bfa3824a368bc518563ffc73484711de22f546fe8e091e8a51b45e28c2b1ffe39a42388ef11dee1a047aa875f210e1fbc79b8f0d26523c0c6ab8cf125652f565ea8bc5185651b473484711de23a549598f3f21c23bac42b900123f60cd494a8e3700ae055474f90270b9a040c76a4bd59da6355c9048e5d173e4f8c7ea8eeb10ae400438c808f0d2647b45ea8e81273e3cdc3f791b7210d50a673484711de23bdc3408f551e064f8a8dbce37236d2f568dc8bc517622e749578e51279a45f45ea91c0a7c7385c3278fbca36f39a42388ef120d23baa94acdfd1c12421c0038f610fde3cdc73484711de23bdc3408cc90c9e48843ab84252422520a7ffc1231ffd33c670b864f1f794b8e2078bc4a53f4d2c94f54c5a696531296dd34b25b5507e9a5941ea8234d2ca08509ba696426a959d34b25654a0e9a59282a6fb4d2c9be53b5a6964ed2a4bd34b292d53069a594c0a5534d2c954533ba6964cea995d34b2655469e9a591a6a39b4d2c8e64fdda6963f7277bd34b1ded43de9a590f69f434d2c7d0514fa696453a8eed34b23b933ce9a58cf2a1cb4d2c8724dc7a696371a80cd34b2031451e9a591469f5f4d2c60c8c1324fe3f7279fd34b1e7d3f569a58fd49a772f1473484710ebe055469d5417a8da11ac5e28c2b1c9241340478693178a2ec4207926f1b3647027f5cbc5185651b42358feb0d663b32784ced329963c227f5c08f1fd648a2771cee31df9536e68c925a978b2f14a6d94171f5e3fac9719417178a536c6788e6908e23bc47a28e3f0a961d048ab8bef252a46da5dbce951da63c4a7d7d34b1e8a39a42388ef1282e3ebc5e294db19e22edc71f854b0e82455c5f7929501a650425dbd417178a536c97191b726963d1473484711de2505c7d78bc529b633c477b86811eaa3b6c5db81651426023c5e28bfd255e4f8ca148f7108d6309c8264bb7a2ae2edc41c868b1dd63864069927525992ede73484711de247fca0b94db1f5e33c446f8c5b18b23a0c3f480d323254a5646f91ff1dd61a2c7fe52e3a5c6034c9a58e6908e23bc4a0b8faf29b63bdc3408f551db60b5c96651b7a696536ca0b8faf01a650427d7d4170296536aa0bd4db282e193c9a5941729b639a42388ef11dee1a047aa8edb1f5e1d5c9d84fafa82e2f145fe8b9f173a4abc7408ba91f5e3b4c8db8ba9178a4a546c98bb6a36f32dc8db934b29b62f146788e6908e23bc477b86811dbe17046d98da51f4e3acc7588783236546de8db916919ce4bf491383af1ed93ebe5d48bc51f1e4bb467192951b262eda8dbcba917fa360c6088d7b107a42e497e88ef236e458aa0bd34b178a2ff4a6d8e231cd211c477892af282e4d2c5e28bfd1b0639a42388ef11dee1a047aa8edb2416322c7d7934b17a2322c5e28b9f1cd211c47788ef70d023d5476d8b9d255e44349a58d7729b6067c5e88bc5199239a42388ef11dbe17045d7942f011a359c8f491ff222e38e406c8e4f1a324d3c5e28d7717fa02541a89434a69f3e9c6fb8cc527ba4d3a886d2e1221a3a0451b91e89f5f354c8a9915518222ebc6bd92091d023b4c41e8faf02ca3fac8b18063217223bc8db5417a50647fc79f9497282e3a547408db11da62ea4a3b8cb71f1d46de6128fec9f5f4d2ca6d819f178a33c473484711de23bdc3408edf0b823df47588451236633a47d351b399e20eeca6d8deb19923d146629221170e407485788e51e192f169a594db1cd211c47788ef70d023d5476f85c1178a322c5e891b31b3e37d46f98df71e063e9c9048f131cba454c6bd8faf1d0237a404a91b720f93ebea6d814b178946ce9a58bc51916536c73484711de23bdc3408f551db646cc7d7808d146e4b8462f4fafa69646cc7d78bc51916536c73484711de23bdc3408f551db6482c6a99155107a317e0a58e80a3674d2c8d9800b1e6e3ebc5e28c8b29b633246788b9f1cd211c47788ef70d023d5476d920b1dbe170462f814b1d5234748dd91bd1f4e3e5c9a58bd1173e39a42388ef1173a4abc6bb80951b6a41f425d86c122fa2ebc8db8d731ace1f947754f979cbe354c9888f3f175e35ec6008eeb12ae41445a487e522c5317e9a591b3170e3bcc80e800b1cea1f8462f8faf29b62f140cf8bd11cd211c47788ef70d023d547818d5724123c4c72e91531f2e3d249a58cf118d2)) (q (ReplayFast.packedGroup 6 0x335c5f78ea11e1a25641619076a54b3d148b49157258e39a42388ef11e124acc6ab8cd3254945a68b4946d0b9a45a4a36846b22ce2ad460194e3178945a62e08edf1c9e10b42e08edf1c9e45a45e29167156a53b42e08edf1c9e30ac5ce86b30eb2370461091311d5a45dc22e8f1b176216828b4cdb922ce2ad46018bc51856417c8268d851b8245a489b913524de1f741a491c2a2d336146158c0320be45a420f898124ad35ae7888d6a9fff3d8487c5169980630ac1a4904ca2db001c7d28f6123813e9673484711de23c249598fa51aad459e95791670b9a10b48b65167978a300c6158edf0b82459c3ac8e4f22d204dc7ff8d95252945a66018bc50d66459c957875922da2e745cf8af522d211ac61593a70e324dcc38591fb159a44ec722833522f6170476f8e4f0ac2456c8ac92c71cd211c477891b9021241fc71b809516b23e9c7048feb173a2e7c9578bc515ea45a40848c030d661d648b68c2b274e1c649b98d911b1e1df47f688ef1cdd3fae7f58e3f0a962f5495c90a7184217bc795924b204e3a7c78d869525be3314959909b1faa3b4c6ab91bd1dd53cae8708f2b1e7e537c7d28ea0a57339144b751b998062f143598b9d173e4abc8b38af522d230ac3ac916d274e1a4c8dc937325722e7c5ce92af290a494295ccbd1258e39a42388ef11dee1a047aa8edb24164ae4a528e8122aa1d5c84d52b99cd211c47788ef7257239a42388ef11dee1a047aa8edb2416034c16b8d52a5734acc7d48ed325724824885537397622f128b3ce19178a1acc61592af22ce45b49d391fb066a1a4c2e08edf1c9e456c8ac8c03173e2e74829870b116e45a478d8bb30b423fe46108d931ffd459e5e28c2b1b82459a9bfd0871a56429a963cf451dbe2f149578bff258e4dfc9b9837f237e400c78592c7173e2f145ce92af22ca46fc7858edf26fe4b1c5e292af278a0c744e58bd101523c2c9fa945125de3b7c9bf8e2d25ea1c2c6898e3720a638bc89e8b9d258e45645e286291e3638bc9fa8e2d187a3c2ca2892ef1c7a456c7a28e6908e239048678f0d0c9a27dc1238c2f201e3c747798e7723163edc29b8d0b1762103c81688410a32122c1ce90c928224234876513da27a39147db87ef1d76333481553c5a2da37049585165a2d22ecc1488d7b22c9400e8fd915718561acc9d3905f22da307c80153739dbe4dfc9638b9f173a4abc9a8937322d13c2e9fa945125de3b7c9bf8e3d258e388c5cf8bc5173a4abc2e08e390eb2251c57a8e4f22da45a46898e091e16403c091870b17a24d4418e93c50a7219342fb815f1c6e421c7db8dfd1c8a40fc72090cd19b2420a9facedf26fe4b1c5ff8db7173e2f145ce92af0b823e9c9fa8daf02be45bc8b9912d22d2272c18e8b9b1b062ec48f593c70eb2251c8b693c50e161ecc92f53c79dbe4dfc2e08fa7173e4fd46d7831d23d62f145d88d831736272c8df80a902be45cc8b792c717fe36dc9e392f50e161ecc92fcc2f1b7a103c92f8fed22c61cc46c5903f088e15046a792311cdd4f1e76f8bc5255e4f1a8f5d1bf015224948f58bc51aee025483d93c517ca251c83a53c7a8da4f1c8b6512da58e2f145d98af5052235ec8b250d1a2ba457c73484711dbe2f142e08e0d1c12409c72794a3801e35fca5150cfa19e32ec86853f58b823b7c7d38daf258e2ffc5e28b9d255e4fd47a5922d139645b48b48c311b762f648b34ee39cd211c47788ef70d023d5476d920b1dc54b1e70c92c6979b1b5c57894a4a58f4b1c5cf857b17fe3b7c5e28b9d255e4dfc9a8922d24562f346ca812322594fd676f85c11f4e4fd481e52c7a58e4dfc76f52c78af6386496351c5a56249ac8e24eb79e063ada963cbff1dbe2f142e0922d24564b1c091946d1c9d4dce5e292af15ea0a449b954299bf64ca28e0cdf726594fbe8a18e6b27dd509e5e285f30b823b7c7f7946d1c9e36ec61888f72095444e7d48e5e9fdf38b438e8feea0ef48448dacec106c244faa5ecc0329793fbea3688f71fde2f1447b91b510393fbe7f78dbd18913fbe5e285f3176223dc6178feea27f0b0c66984e7219946d661791b4a3db23148664f099cd211c477892b321363c22624d0ab189241c25e3ce6908e23bc477b86811bea37ac5e34fffa8da2f14615846b0b823b7c7ff8fa70d7e413455a8bc51b7a103c92f51b59b7a4a560ed925ea82f36f4207925e9fd72f14615946d08d6170476f8fff1f4e1afc8268ab51b7a103c92f4fffa8da2f146158fff1fd611ac73484711de23bdc704941717aa4a547248cc5209a3f549598fa921361c6404791b521c23b4c6ab8e5f173e1acc8f68d77176244fc775907725c6444c8de52959fd651b45e28c2b1ffe2f54a0b92951fd651b45e28c2b1ffe505c20794271c122f14615946d238237eca14908720ee438435993a71e7e2ad472f8bb11aee458a8e0ce0928da39a42388ef11dee1a047aa8f031aae482495991531e8a355c74a8f3f21c239a42388ef11dee1a047aa94d308d62f146158f0d069e470471b8659204e1acc9d3942322be2ad294ad29519e146f68de93d71e2648dc566870b1f4a40fc72290a6a0032f1482a907f15ea1c2c78952e3973a4abc08492e2a27f17cc77ecab920d14a5670491bd252a421c84488cd1c6e51b477e913f28da2f146158e6908e23bc477588570be6400404791ed20d1) (ReplayFast.packedGroup 6 0x3b7c5e28f3f1faa525c74a8bb11aee37dc76992531fde4b1c7ea8df71e8a45a48ab8cd729be3cfca2892ef1dbe36c46d394cf1d423b247bf8ea9149e505a929d2531c6e53dc5f78b871de640225f7cfef1bee3d148b4915719ae51449108cab25a63e3c0698cb6a4a735dc5e294f31c3241f2804d0871f6e382480453d59fde37dc7a2916922ae335ca2892ef1dbe002c3f79221210e3edc7048d371efd505e79b800b24413fbe7a2916922ae4b1c76f8bc50b823e9c7f78f7f1c9e30c46dd941727aa14ac9298bef27aa218440e8d830b823b7c7d38fef1c9e36ec5e28c311b722e7c9588db51aee1d645ae8095226a44c483791c51b3a4b8c387907a97df3cfc7ea8cd717de3a848af8df31d52459c76083610eb22d7482a91331c5e412a82acdbb178a30c45cf875916ba025489892e320a94ac65e28bb10b823d1476f8fa71fde393c6dd8c3122d2455c73484711de21d645ae913323f24ac471794271dd6059c2078492a563494ca0b8f451dbe17047d38fef1efe45a48ab92c71cd211c47788ef70d023d5495892091da63c0c9598cd322be444c5f78ea91e6e3b040058361244234e486752b1a2a639742e08edf1f4e2f147f78e4f0eb236ec5ae92b127aa2d249638e6908e23bc4a518bc5176238643ab8d551af63fe2a51d2b325da3b4c740824906c64b4a825cbc51e8a103c786904b160238fc8675253a7aa05942e08edf24a63e9a889ce6908e23bc477b8df91be6444a8afcf4520514f565e285c11dbe3e9c7f793d51c9d45768ae915f29454f5661893d4a6d338bc24954178b823d1476f8fa71fde393c5e28c3122d2455c9638e6908e23bc477b86811eaa3c24a0b8edf1efe2fbc7a28f0d0586398aa0bd4d306a2494ca0b8164a4a70d446d98bfd2451449e92991269cc737cc9968e6326513fbea368fef1cd211c4778936906a2533c7758f451e1a4da41a894cf21c2378c5a48e3f22d2455c68992c71cd211c4778938122fa3d147868de316924da41a88e3f22d2455c9638e6908e23bc48b18f451e1a346c8b491570fe23b041b094691e8a3c348b49157258e39a42388ef11e124acc84d834f1aae4ed49768e80a2c7458c7078f451e1a378c40e936906a238fc8b491571a26335c5f784e7219a193492d80871df637cc7a2916922ae2fbc66b8d13217a3c3277dcf4528da298c5f78cd71a263c3427390cd06c23d844fb8dbd1cd211c47788ef70d023d54a698f031df60d3c904819f0c9e3b9491091531c8a367c80051639e124acc6ab8cd30b3a458a8bece6908e24da41a894cf21c2409c7a28c211e1a378c7788ef70d023d548be8f4522d2455c5f78cd71bc621849b48e3f1a26346c6f991ed1a1237cc66b8ea90fe23b041b094689a133b8c6da8327236a48449098d090f0e43341b08d7926c639a42388ef11dee1a047aa8edb20fa3ed4806517d9e06482472e917d1d0244149f19152a7033c24959909b1da6355c669859d12b23ad4760836124de139c81a51059afe36d41939104a2fb3d140a580d31df544165e28bb110c22d245cf8b9d255e4dac882907d0e2e45f2806c717281d46d668991b4a99f4b1c79f8fd5299e41da8b1c9591d69400604a906e9bc74da41a88e3f1e8a51b47f7916922ae4b1c73484711de22f148af8a631bc641dc8708eeb20023d147868f4522d2455c5f78cd71bc64da41a88e3f1a2639a42388ef11dee1a047aa84e7219a0d847608f61265248847818cab1f7a4da45e28bb11aee30848b150019e124acc84d8ed31aae3de49048cd31d5253042ce90271d82253c786834f276a3a048008e370f66025474f900d22a542f627390bc9bc73d14a368a6322be4da41a88e3f22d2455c6898e6908e23bc477b86811eaa2f146f18d9f2702335c5f78df31bea37ac6ab8f031d623a549048aef1e7e3de48a990e1204e025478684e71b7a4334837864d23e2496ca32808727ad4e067a2946d14c6457c9b483511c7e3fbc8b49157258e39a42388ef1178a3c24959909b1faa3b4c6ab90e11dd63de49048df9204e454c04a900127023a02800d2c71cd211c477892b31da62e7c5e28b9d255e521452a92ed28ae40029c0c59d19a61adc75a87f107fa3b049da934b27014da65e28c2f26d12f1e7078d1302ce1c448d694499d7649329b4d369282e2f129b4d46d258e39a42388ef11dee059440e936928922f1c9598fa91cbe37bc6fc8ec9292a355aa24d46d103a4da45a481651fde48745fe8db324512f1e73484711de23bdc3408f55178e37cc6fa9495289145de1a78e66a43b3d148b49157258e39a42388ef11dee41dc775921d17de4acc7d4909b1da6397c9768e8104920d8c969521d9e8a45a48ab921d1a264b1c73484711de23bdc3408f551db6482c8bb8e5d2136455490491ed1e0545de7a2916922ae487483b90e11a264b1c73484711de22f148bb8f4522d2455c90e8d131cd211c47788ef70d023d5466b913722a63b8c9048f031d5246d47865177a5664a947699176a5db2f149638bb11cd211c477892b31da6300452a92ed20a149be7a2916922ae39a42389177178944de7a2916922ae48746898e6908e23bc477b86811eaa47b478193e2a2ef13cc0358e811eae4bb476151ed99ae325c79b8ec100160d848f69220a2cf3a5472f8ed327c54da66da9368a0ef3d148b491571a264b1c79f94df1faa))) (q (q (ReplayFast.packedGroup 6 0x3bdc90486811da64f467aa93d098873d1458c8bff1b5a2ac48878c4324594a966bb80d9011a2ebc8874f099be204a48444dc7992a324c6e34d0d98f231d48a552c79be635347bfc4252441537e62c8c5b21d534ee78c8f0c9ba337446e78d52a8a339a46b28f3ca50f3c0c7ee9286a5df1b1478c8f0c9fdf3d547a2816b1da63c0ca4a8eb097c73d1458c8be2a953368c11094a8a33f3d147d492b3233e3f728b4cc8b1f1e2ea440f8e1919c53d167a28edf22d2455c7f792ef28a234ec75d94df1efe344c9638f4522d233348ab52c7a19a139c78654df9e8a45a48ab94df258e2c0478652c7a58e34347848fd51a764a945fe8f4522d2455c7f792ef1cd211c47788bc51e1a4eac9b78eea9a1b34348e58fef1bee3d148b4915719ae514476f91ad000e3d8491094cf23823dfa8d6d1ad1c5e3b7c9578f7f1e8a3fbc6fb900922d2455ca2892ef1dbe2f142e08d1b29be393c84487591e1a2c048e085b107de466471d90e11fde38dc70c907921a214aa8e5cf3f1d2a397c76993e2a55f4abc69d51ad9e8a45a48ab8d3b1d763fbca2892ef1dbe433c8d682e71efd34ee6868f4522d2455c7f794511dbe002c3f78d3b19ae37dc9108cab1f7a3b4c74a8f3f299e47047bf4d3ba54a34347f792c71cd211c47788ef7178a3ea47ea8e5f21c237f48048e371a761d7c0aa8eeb204e1d0425694b923954a9668692c71cd211c47788ef70d023d5476d920b254a2f5484d91550c9e1d5c9d84bd59fde4b1c5ea8f4522d2455ca288e6908e23bc490e907720623d148b491571fde514466b92af001651b2818d2b32062355c8da8f0ca43b3fbc9638bd51dbe3dfc90e8bc50b823d1476f8e4f186244fc7178d0d1fde45a48ab92c71cd211c47788ef71c6e370c76f8c6d1efd370e7d48fd51cbe43847758bb10be6055481387591b8645746bf8b491f024bb454d86fb1d023ab48fc8773291d487680487ef1e6e31b481852a59e8a45a48ab8fef25de3b7c9528f371d7640c48d68c6d1efd4a967f78f4522d2455ca2892ef1dbe002c9528f7f243a3d1476f800b254a3dfc7f792c717aa1fbc8048d0d22d2455ca2892ef1cd211c47788ef70d023d5466b922112a634e47de90cf1e060d847608ea924262354771521da0623b041b082e7219d4a967f792c717aa3d148b4915728a24bbc6899077254a335ca36d4cf24414abe7a2916922ae335c7f78d1328a24bbc75d90cd09ce3c32818cfef258e2f547a2916922ae4bbc73484711de23c2495990311aad31b67a2916922ae335c7f792c717aa51449778e6908e23bc477b86811eaa0b9c8e08f910b62002c5c38cb523b23c34a6f8e6329a63b945a98c6d0d3144fe7178fef258e2f546868f4522d2455ca288e6908e23bc477b86811eaa3b7c2798e81199a44fc7a2916922ae33347148fef258e2f54686945125de2e7c73484711de23bdc5ce92af28da344c7049077243a43845a48fd7290a0cd48b38fa9189a4f548438ebb000e43347b093a0a2cf3fbc9638bd51a1a3d148b4915728a24bbc72f91670ebe3e94843513f9efe44fc7a2916922ae3fbca2892c722d944fe804875f1dc6454c72f92091f523c0c8e094c1001531367348471178a38dc32c8c4d0ac2409a686cf4522d2455c7f7945125de4b1c73484711de23bdc6868f091f5244fca6e93171e8a45a48ab913f29e63fbca2892ef29ba344c81592c71a1a35dc73484711de24acc769909b24a643845e28f391dd653dc937531797aa3a8475491b51e1944fe7a29169199a455aa6ec5c11e8a3b7c7278f7f258e34347848d77178a2ec473484711de23bdc7d4925321c245a48ab8fef28a24bbca7994df29ba44fc76f8f7f29ba17047278db9258e34347848d77178a2ec46c1925321c23fbc5cf8e6908e23bc46d88f391dd64c5c6d08e0d21a2409c0b28b8b1efa35cc8935317a9be3d148b491571fde514497790890fde3c3458093aaa27f3a847548f370fde3edc8448e371b4238348138f0d09be2e2c7b28b01227e1bec8678d1523f238bc98b54dda58e34346bb8bc5176239a42388ef11dee3ea47f78df117aa3b2420794dca9e74b1c6868d77178a2ec473484711de23bdc7d48fef29e637c45ea8ec9081e5372a79c9f71de60d8476092c71a1a3c246bb8f451cd211c477892b31da63bdc7d4916922ae3fbc9778bc51d5240247508e371b6253cc7da907d011a3c4a686d2531e8a45a48ab8fef28a23b7c66b8df71a1a3fbc6fb8f4522d2455c66b945125de002c5c38ebb1de63e2c6898e09219a42246828f0c9f173fbc6fb8b871de6402471b800b1d760fbc7a2916922ae494c870945125de2e7c73484711dbe2f142e08f7f1c9e537c8448da11c1a409c78684df1af22c045c590cf1eca38bc27e8f8b11b216c48cc92e31c7641e2686d221299e47047bf54cf9fde37dc7a2916922ae51449778d1b1c123c34a678f451e1a3fbc8b491571a2651b468d8e19195637dc66b90e128a24bbc73484711de23bdc3408bc51a0a14dc4728d0b1a1a433474f83610c9a091c75d8ec1228245148078e7723164f549088e39015a328c8168e371e3e1484969902f29062eec80581031da6196487690791d6242d439591af2929533e84487ef0bee3aeca3454df9e8a3fbc3158f0ca0133d148b491571fde514497790091dbd494e7a2916922ae3fbca2892ef258e) (ReplayFast.packedGroup 6 0x508c42090d925da297478d91ef1cb542968d78d951b263d92a08cfa91d413cfea3a8f44a1c34384a4b4ef5a51e233c8ab4fd599ae34548158c9d06c150267a28bb1081e440c6bd9408a92f525c7ea8ef51e7e5044852538f9bda3a12852cfd5214a38645f15285a50a4e3a852cf3f1faa42946208f8b17fe2edc70c922c98833e2c7ea8bff1c32488a5dbcf45025a2ffc6c18db7176e2ebc88f8d7b024631048958bb91846448aa08cccb1b5a36ac72f8ea10492500280dcf8b20353f567ea94970296034ca085497a92e3a0470c8f5924de525c7408e1917523cfc74a8ed319c63c4a5dbc9cb176d34267c59223245636bc1e28619252139a6814902a9eb349bc7a28c011752360c6088d7b220642e461288ef223d3fde9378f451af62ebc8818d83182220f46008ff721714be685a8ef11a8611c49388c1518324be29b4cd3d271d30e65e18bc924f14426805933d19a60b0c8848c391c8e44248f68e8120164424161933d19a64da47c592791db64424161933d19a63d6472382c312b24cf46698e1d176231bc2078e691fe6457475a91b526ea3ab4a1c4f599fba3d641b08ec128c64cfca1c8d61251e4c8a7acd1351a2a139c6de9481219a059c7249375203250e438e88f71eb14da679e93ad25aa1fc479b8ec126d130e679e93ad25aa1fc479b8ec126d30d848588bb1185e103c8da90fb1fe62c043ac8bd526d2433a858d4a31fb947b68d78f3d1dee0b0c4ac8cd3051a3ad4760836123da3de4a288e9920320d3c9da51eda6ce3f72884cf8b0586256499e8cd31e263b4c74a86811eaa3b6c93c8e81051a3ad41fe8ec11f0e442472493ad26ea47b47d48d2d1a6234ac99190f91d6231c46f690aea21325641618cd30d023d5476d92791d020a3475a8f370fde0ff47c3933d1e263b4c74a9109173e2e7462d8c5901a6052c5e951099f5244246fd8f8b17fe3d5476d8f131da638645f18eb1251e239491593491f6e422471092a30052377485851099f163cf45ce8b9f22123c4c7698e951f5230e46d78bff1c3248b2639ceb518e640da8f6cf131da63a547568fa8a00b449c6bb9004a6833d145d48af51af64d0283bcf8b0b3e41da860d1271aee36c48605001930e3bfa812cf45204a47fa920cd1524813bee6b18f44a50b3e0c964d15d1ca534e674a86811be637b47d48d391d612f5668a8bd5219936669588f451806309c6c28ef720323bc42de945d245e11c46cc834924e2447c94292c8a2c74ac460183491d2a3b4c950933d08e23bc477585bd245d45f600594dd033e51b487d538198225022a51c4e71a2a528c8664de3a4e23d5476d93269ff3323c6469146a1cf402c87354a3908a232487d5113826e3e52a13c8e51abd51767a28c270fca5172825c13722ad44ce5d8840f108141566fd8dd5211218ac47291511c0249628afcc831ba6323c8a34d9d9c124222898ce991afe44c28e2cf45280e397c97b8e80a26346bc7788e9908e237149388c131ec944d61ff8f44a563264c7a24bef952e3d128d7c2ff1e8942d64518f44a01713e47a252e381e63d127c5cb191e8935ce0b58f44a24f09bc7a2526f903e3d12a7bcc83190a427a79cc57f29e5494e6559220993b316c62c87570c9e3272a79cc7f28f94bae35b92eaa4cb3d1440f8e9d25ee4a8a87acccf1be6375487a8ccf24ca37cc6ea87f11e6e002ca6e931722a1499696a8b6114ce3e8287ac3fd25aa2d8453383ef29ba32346ff90f71e1a47746a890fb26aa382464f926521e94c5e6ff8c9f22d9537638f932ca2db3cdc00587f11c1251b415492589f4b36d404a810920f539966688e6528f94e866688dfb138a39fc9098c77228e1fc2a15cd77021250aa9eacf371a9952a660594a8a7cf35fc5d493e6989b4abc7405167a66226e486654859e6e39243f79088a4f736bc605907717be49ea5e6c9f917993f5e37494469dc73ac49598d39891e2f8aa47cc8b27a237a66c18f45103e4f5c9048c11175e39747408de91802447c47790b89863332462d8c591be653044878c30a3f311c477892b2a5db4bb42494ead9e8a2c647c18d3d1e96394a976c65f10813e0677b8680a2bb346c72b538d9e8a264c9c6537b9a2a1dcc8154edfa6f63b7aa02d4051dbd50de76f8d9f286d39e676f8097031e39e27d6cfad1dbd3e567ca8ede97af2f5c76f53afa75e3b7a9e5d3cb1dbd3d4e7a98edea5234a4476f4fa79f4e3b7a949d2931dbd31b690c86989b870a449514c5d811a317289fce091a3214449264c3190fa43aaa36c69b19924882818cdeb26a94ea66df93a8a0ef36bc605922ca5eb1c2c97a894720fd4906640914aa89351248664c99a38237dc5c38ef326fd50e69908edb24f139a65cf8e69220635dca1c900726220a3451a920719323a02a1cd27928724a8a61cc023036630e2727cf45103e48247c78e5d1c9e454a878cdd5199e43c2757cf4517623f6c9cb54c3975a530a77acef51d5e525c9205401a8020d8c79b94dea43b38645f34bdf97be48b29d8cdfd02aa421a5efcbdf24492f5642288c922a152e67f88d44a1a332ac9104e4fa6d63a02a6dc48b29b5402632c9086a55f2ea445e8ce2a613482472e923726114d5666493549d7f0aa475f4d019a0634048c854cf8c560ca47db51ada72a3ac28e5cf4516323daa9b7cf4502d62ff491353d19da63d140b593d0978b)) (q (ReplayFast.packedGroup 6 0x449c83e507ba24e41ea83ccbef20f141d65f79074a0e746bc8395071a26a41c2837d13520dd41b6971906ca0d74b8c8355069a5c641a2833d2e320cd41869589060a0bf4ac482f505397de414a828d26f20a12f668058492a09f4b8c8274eaba5623aaa826d2b120993b369588ecca08349bc820503ba16a40ea753d26f1d4d2f6e7c58f4517b62f64915922d025a4ee2661d2b11f163d145ff8db71b0a41340d88349244a447c6ca8ba524a94bce31592f3266146b67a294972562300c6948d3b280a3c6c5a981d3235a3fcc2168dc128ba4f046618e3f13c63cf43158e651e8a50dc69d8d29280a46b47f9842d1986278c79e862b1c7e370495e89131c724f040e98b531e3632ec1a78fff232a0ff49758d5727fe3a641868e3f13c63cf43158e0d0cb246548ef949f03c237849bf53ff9f163bdc959868126a24ffc7894e65a0323bac73291950176350c40694889ccb3e2c34083fd07de50a475093ff1e264d447d48df729b9330e9588f451a523fcc6e08c031b062fec826925506922e947ae51ad9f1634a4a028d3b03a62d4c78d8e4317f64a848d68cc3200e3c0c9ff8e651e8a4ac49508cc327fe46b477b8d29280a34ec0e98b53180632ec65a8bfb21c6517409b85bd245e3cf46ca905f0362203480d8e491a863d7c1578ece9ccb40641a78e651c7e278c79e862b1ffe477c7af82c71dea4e548928d6125564ab43d08c229ccb4ac47c5834f18722d4c6018e431cca4ac47a29135187230d46018fff1ea64f2c6de92cb20be41345d287ab06923a049dc82d7215602549554e659ebe3bd4892905f25561eaca2a8e8098471e0c8574fff83a618ac9778df71ffe5372767c5b11d9e4702661cf45256246b461a8d29286e501469d8c0319762fec6618d35184644d40e98b530b3a0d3c0dc92eb07fa3b048ca84e51c8a34ac3158f771cc63d4c71b8f5f13c636f46d7907098474064871945d026e48bc79e8d9520be06c4533901b1c92398c7af4cc3a35a34ec6618f551db630e46118e2f0b7a1eac732901898474b8c7aa8edb187246b4a1b8d3b16a6330c65d8c231f163d5476d91ad1dee4a847698d29280a30d499c8d3b03a62d4c6018cbb196a384c5d492f922ea0abc05d9403260e0ff42ca87831db2378c75886990eae4e5469b8d9903724652611ce8111be0a3461192db255640643f281371df934d677b81d316a638bc2de87332032350c1a781b9055e4bac1fe8e77232a34d486151ad9f164a847698e951a52501469d81d316a6300c7218cbb196a1a047aa93ff1db63adc3d58ba922ea500c1fe8ed9235a49bc5d48e111c3241228d6c6990b621e848d68fa8a86f3f7434094371c824ffc9504e419fba1a04a1b8e411eaa39748cd92089c8334a49d28e410f563a04a4b88df23fe330c65d8e2f0b7a1ccc80a8d4328fa260c09a8e71288d3906a4b92b11a523fcc21693a524e247fc6018e4317f63f2c82f8e41101a38fc7688d4318363fd45a98f58a7ff3d548cdcf1b1e0550dea4b8fdd0d023d5476d920b23fe390c6948cc3197632d435b94371c5e16f43d58733202a3adc6a1859d298a4e944c182af026a40cca238e811d82466c72e940727fe4a047dc91551f52472c78a5437a92e4ac435b91ff1fba300c7218d2919762feca1b8c1b25622ea435b8fdd0d023d5476d8c031c86360c6948cbb17f6501485d87f127fe45d47f98f5d06923f2aa1bceb724e24e947f9842d1f96417c720880d1c7e3b446a18c1b1fea3d6605d90bb1e7a18ac47d81389d6f1a047aa8edb186a4a8476f8c3926723b4c7408e9518464aac9438fa90296034c6f152879f163bd48924c23849250028bad175255534a6a4b8cc3198232fc5fd8d1b187634646898d251a5242b46018d3b18462d4c94392b1292e308c5dc8d3b1a32344c8568c03198632ec5fd846b274e173471786b30b7a1eac399904d1fba47fc80a8d431c7e278c340834f0bd20abc79e8f55288e3b04738942928fa3ada943ce53250a3cb49509133250e3b4c7ee91ff1d2a1a047aa8edb18723d64a4b8e2f0b7a1eac73290149eb33d647c5868116a632ec146943717de304c60a8f370fde38645df90531c6e4f2c6fd9418a86f46ec94094371f513d6674092f9175202ec1579175255637e4a0193070fe23cdc2ca878324b23734a6f5175a4de28dc8284e659d0206e47324c239e8a525c9588d3b1a2642b468c8d291a4a30ec68d8cbb17f62ee461192b1180630842078fdd0d023d5476d8cf522e9308e965927f1e7a3f748ff86811eaa3b6ca698cf514ae37ec533927126624a143f883fd1e6e4e9c8a0933b1ff239dc3f78e2f0f561ccc5dd94a52112350c0578d0b1a0a431a67acc3919e949fe958900b0d664e9c7298f2d1826306493f5175a4e24a1423591749773344c78d90aca50f4a848998f1b250d44ce8058c19182644ca895d2b1180611ac4af904ca34f1fbc00391d9233a392c76b91a6976f3e2c5ff903d025a3d145ff8db7176233ea620cf4517a206048818d771af64a8a688cd11229d396e17390fea3df18a46a14ecb9aee35ec7654ffb8b2a28d4874531f9a264c7a639ce7d1e3a31ca657c8df195d53ce0b38ee71ff653ca9f9cf451b7a35dc3f288f727e531ce2ce8c729e373d146138c030a9639ca625d2b120be312c76650d9a35e402c6bf8bb1173a37145c58c2f0ac2) (ReplayFast.packedGroup 6 0x4cf47fb8f131faa3c0c9ba932097c340647e18b9ca3e33f7480a91ff0d022e748828d431eaa2f4409a82af1fae3b049758ea11e063ea464e8e4ea8cb3cf47be900517524d147fb94651c92148c4a48a6316ba2e749428ef724e2305c6098d5b20d240648398e991cd23f742078faea8cb2ea49a28f3d20ee2e74a328ba9268a3fdc7898f3d1efa41dc8f893211e062e7480290bb1db64a8c69d895917a6334c5f08ec106c23cdc4a783fd0fe228d41a78ee72141519680c88f70e3a51929e9d0ad0f564f2c4f193d29cd3441468a8167061a3f546698e6918e627da7eacf13200e3c0c9518fd5264141ce6bf8dbf20e541a63f288f720d151963f29068a14339ac77b8fdd21b2139c66e8c2f081e44cc74c919517b23fcc6e78a031c72383c9f7909f0b9642828f8d00520ee42ec5d493451fee3df45e09007200a4a8c3278f150eae3552882c8671a7540369ba818f012e3b7c99e5363881e4f7a7becdb306a248fa5e0ccd71a76256416192110fe23cdc7608fb900160d849969468a1773fdc5d49345217637cc6f58df517824a8c6b08f7d200d42ee78993211ebe3b6c9518ce99bf237bc9e84b9da00a1a047aa8b9d17823ea474a8ed31fee3c4a5cec6811eaa3b6c8028ff71e264a8c7698e951f52335c5ce8be119d23c0a5e0cedb1bea3fdc9514be1946a2f845e9c2c31a752e7666b8b9f173a316c62c87f11e6e002c7dc92210eae32ac5e08bd29f73063c04b9150a68b22f49a24d39a2a648247698e5f1b3e37cc69c8fa929564a8a932c1b91a752e9e6bd91030fca50da90dd21b174e2e942ce90190d0250dc77884711eaa3b6c905828d173e4c44740940718723ea49388bff1b5a472c93c8c431562408c942521b8b3a40643408f551db6482c51a828d173e471490d859d286e3bc4238828d20321a047aa8edb24162e7c932910317522ebc9888e8124f24b8487a8f3d1b6a02547da521b9f52486c5d48baf26223d6674091cb24f1486e9058a35173e440c6c98d771af64c4490d92a2a4cb167480c86811eaa3b6c9058a35173e35dc6bd93111c3249927face011baa37ec7049258a88f36dc7d49380a2eb47148ba8fa8a33716749f24ee790ce3b9a720cd1502ce4bbc81550499e7a3ab4011915ca27f34ec89f862b2809484616192109dfb08544af9284a2eb2ffc69b8e8125ee45d46c98d7b17be4a8a69bd20b22aa472c9a48ab124f145d65d49102986b4aac61c92f71d01308e93c8e80a35f4c849918d60a04f4cf493886b71806309c8138c271b7230ec6e093a5225e51749d48f3d14ce1adc6639331198e1adc979834f286e37ec3158f370fde422470689131d31409e72b92851a5211ac8268e3f13c63cf46fd94291c121fc479b8f2324b61fbc843908920aa342c652882529be374c2538ffaa753309c6018d832596278c5d2904d0692399297ac3511b6648fa992cdbd0fca4fcc47b92ab24aa30b47f95025a04a525a962cf451afe4c949624fa5a24e3e92a15d127285552a67c594a8a0174f9c7a24c4da4de313293dcf8b24f54bb680592ec97df2fbc97a52a5a54a3d1290ecf8b24392f7e7c58bdea26b44d49d44c89a4de322281ecf8b20794386870810f204e2d6477f54c3a4de530a62ecc5d1e8948fe6b9923e989344d462454bda56252f2991cf8b264551be6b9946e9bbf377c8704e9f9d3e43826bed1af1af930fe7c58c3e996f49bc65b4f4b9f163d2a9a8cf8b26a153aea758f4499d335cc6744cfb99f63d129dfd3bf1e894e5e9cb8f44a84746bca114f79a35e3de299ad3351e894f7e9ef8f44a5834b047a24bf997f23d12871d0e31e8935966b28f44a5974b2c7a254e3a562538a627cc4f1e89358e6b18f449e6335cc79852ad9f1644927edcfdb1e89510e8939442a4373e2c937921aa8eb51d47a253cda4de4f32a2fd45f1e8952566b99494a7a749bc95893d2a9db4ac4a7653959f164e529e1d3c31e8953966b994e49efb35cc7be53779ae64ddaa55cf8b295552b693794aca6d749bc9b54e51a4de394286fd26f21bd3eae870926f1f5536266c48f44a5ef4bdc7a2544ba8963d12a26d12728993a769378e9c9d8749bc7614be79f162f9a9ced39d1e893c9e9378f269d9f35cc7be4e8d9f163a329dcd3b91e894d4e9a98f449cb339647a2536da0164db27adcf5b1e893e8e7d18f44a74f4ac49d3535da16a4d72a44d2b1245d30266048f4499c749bc67152459f1649129c3cf8b270d4cce9998f44a7834f047a25345a4de4d1266eccdd1e894e8e9d18f44a34346847a2527da4fa3d12876d0ed292d2efe5f78bbea6933e2c9a452e79ae64b9a9bfcd731ef9440e8818f44a7ff4b147a25255a4aa3d1295ed2bd1e89443e8878f449e533ca48704fffa04e4382811cf8b204547fe8ff9496a02b4054a4b5021a0423d1289cd1391e8932ee88c8f449eaf3d5c87054379dd6525a978d12725e13ed68938fb49f5f402c7d752bfa0164afa891d1231e8944be8978f449ccb447c7a24fc3a4de3f0a5eed26f17b9352e7c58d4a9f974ac47e54fd19ae63f4291ecd73247948ee6b9923a9ad33e2c6b44e879f163a1a9cdd39b034148b67c5922ca5c73e2c91550b9a4de42e2914cd732451489e6b99226a15744d485552259f164892911cf8b24453f1689a8fc4a11744d48454f65a35e3d9283fcbef20fd3f7e8938fdea0fb))))) (q (q (q (ReplayFast.packedGroup 6 0x4f5c5d78ef7288e4824869857f0492454ca3a905b264a322c9eb8d7b175e440c4608e19221d51d694581ff1dd251d4904915317a22ffc98d8dad245a3bd49478ee71e1951d67d48ea128ea4e5a869d05b19164f5c9048e5d1fee3a02a3acc7f0d1638940098f1d171e39ec3f4918717fa36c491493531c7e2fec81b89f5026a4b0a992d1ff20b64c9464593d7241231748a95409a412454c64593d71af62ebc5e88dad26362ffc621902325094c9682d92091cba4c948ff8ef720b6322c9eb940928ea3ea2992c2491d01416e9048e5d1f1e416c7408e191d3943863c1875f213d416e969836320b548169388c73215942969e594eca71b27449c65069a2ae34f466e8e56a0b73e3c904915320b6355c8e592b2a0b73bdc727920922a63e3c8e58fa91d9e3b2482d8e3f20d236c49b78e1b1aee3ed4852930911be332c71b857f1e7248140098f1d1f9e0c3487050a5a3fe2ec42079396a0d34cd4a1b505ba3963ea47508db1247d417682e8d1b20b550466d98daf282132565df946d17a6403469d94b9a97250a29a5d46d1be62efc5e9900d1a764ca4a5cce630fe2324e760836128d151b6a3693351e063d543408ef7177e324c6ca8d9329721f949a5946d266a3c0c64994b91b3e41a464a534b9fba4d2c68a8d3b09ce367c8068cd717823e4486694050c9a4f7471c8711214a3a629a5cf3d11ee49545fa9102a97338dc6c98d9f1eaa1a045df8e591fba345438e94b91e79324e6498df71e7a1c74a3693351e063d54340934b1fba324c6fb8f3d1bea401c5df93251b7a23dc9f98d3b1876139c869534b992637dc6b28f3c99272efc6499451192a34548348e372971324e69d87e528da4cd47818f550d023bdc5df900d19ae3f742738d1519262efca3693351e063d543408fdd1a76139c3f28dbd11ee4fcc92a8c2d0e3a434a649cf3d17823e4486694050c9a27dc70493dd1de638e438890871d3238dc6e28d7f1ec952e65e08d3b201a335c2738f91219a50144fb8e091de6506264acbbf28a22f046178bb11a761f948068cd72266139c99790cd1f221934a0293dd1c7212b45ec5069977e5144a3693351e063d543408ef71a2a2f0469d900d19ae139c7c890cd280a19349ee87112847508c74c50d3977e345499a9007201a335c624928524e233d49558c9d06c2434c7179068977f2efc9388c7321594f369e68c95192652e29e6d4a5191e3234a5c50e3a1c63cf25dfd0ad0b7a2efc70c93cc977f38649468ab9177d515e9be946298e704dc2de8c271fab300c9d3905f19cb10b49424e698b7a4f2c82f54dd98b631646f9814b01a63a1479190ee9dbf1c7c34d8ede9baf382c6eb4fbd9aee36d424b8fb4a8db51b46458fbd28da322c70b80d31c9d51b69eb8baf1af61f9488150b397ea4952820c681255f3d5476d5473925a34544a58bc128e63edca0285f70a22403a5e0c4c31a7533a69e98b9d215a33a4a5f8bc1255e37c46fb8f5f1fee4102957cb9d215a33a468a8ccd27a634ec27384c324de43344fb8361233a2e7485693d31a76130c2738b531fee33a4a5f8bc11a2a4abc6ee8e09280a3e443158f5f23a231c48599040a55f27dc7798ebb0c9a2e7485693d31a76130c7fb8ce9297e2f0462d8c59211218ac472940529b64f5c8a4917d1ebe4f42937c84511925012820d04124de4aba820d3d11e2552fe6668bd31bf63aa479b8ec106c2528c69d4bc19fae167c9fb939519d2517c9e98ba91802401c5e08f551ac21a041dd8ff725461e0c8288ef712ae2b4480c8d4325de04d43af818127f652fa5e0cf031fee2f02a5fc91d1eed3f5e5e48fd697834a847898fd7a67a4a3c9a84ce997c22e7485693d323fe3f743408f5519d238bc4ab83af15a240546a192ef026a0abc7eb8ec125ae2f049fb8f0325424cf49478ff726a23c4a5e0d3d317c233a44ab901525de47fc5688d43055e2e748568e2f026a3f5c76092d7075e3f743408f551db62ea46718ff71e263b4c7818e951b123ea464e92a299d32f847ee86811eaa3b6c8ff8b9d215a4f4c5d48c01268a3fdc8f88f1325463b4c6748e9517822ea4600859f20a12f067d4900d17823274781800725f23a647ed8d7f22052f866008a551752386482852f99c1a0554a0c8d3aa177130c68a902b219a1a44580900f22a12e767218b9d1dea10b42e69285217630043d58ff717524d148f893211db64a8c7898ed325664be4a1c8e951f5249c47098d9917c23f7478d94bf1e0542ee60087ab175242ec71f8c271d9a172482050bb973a10b42e6928524e230043d591f11c863bd485d93d328da36847048d3b1dbe51745a994dd0c56074c00593ab23be39a4a1b546d973a10b42e6928524e230043d591f11c863bd485d8e4927a651b471b8e19177d2f86615840f21cd39a605d92f8a8db316c62c90871932001c2fb81e123c6465c7b08d2928da4f740cf8ca321dd2e765d487ab1802309c83085c92081326638f8c98a3e32ea451b9050a8cb1d6495e53d39e7a4f4c79e8f7d1c2651947178957075e29545688ccd23e229544ab8f7d200a392429189490592298c5ae928524e2305c5e18bc91ab641cc5ce8ef720323f747348e98a3e341dc8f8907717522f845d48fc3220a345483b8ccd1efa40145ce8ef71a8604d437482af26320d844fb82471d823c7473b92eb19ca430c71d90751826) (q (ReplayFast.packedGroup 6 0x34ec6ab89f71dca23947584ea19d42482472e930920b63bc42388ce91d023f0c46f8de922a64d049509271267a3b3c6d88ed11d9248fc78d8b53266a0d4471f9347202a4da49d684e726ce23947fe824718d64652750ceb91d4138f66bb907d1f6a02347894eb99f864c2435b92091cba416c778847119d23a041468ccb11be37a48a98d7726824a84938933d1e323ae482d8ef108e24a8499e8f192612482472e8e3d19d23a041468ccb11be49c463f8caf268e309c7e59033002607fc73e91e528c24b4467e905d2796409a75cd015157248149f987e50586139c9b4910325aa4eb45d783fd1d8239f47898361002638648678eb91fbe38bc6a18e15232242d47a28317018a389c63081b11da2446425e90009f97300c71787a7274e350c942880d1f953f0e6f4920922a62ec42079396a67330ac35993a69a4335ec881502fa05e403a6f4cde920b63bc423892091cba4c2467483631d0137a682d8ef108e2482472e930925a633a41248e80984b152ca4a5341a0b63bc423892091cba4c249a08ce91d01393e9048e5d1d02454c72792f7191630946f452d9a3c6533c96c8d20a68348249a0915326724f5c62e930920b63bc423892a124e2482469d934122a64ce49eb8fc328122d4c6658baf18224b4c5e88d770d160d3c04692a52786443c6c492851fe63a64694931b1b06309c60193a70b9a11ac73287330c864ea4826812d1a864da471f91390bd21964722908f232a247298dd347220a139ca7990351fba0d847d48ec126363a827e1ce2f09e64d1c9528c27274e4a1299cd05b1de211c49509271267238bc23c84f31a864d1c4068c2718064e9ca3a5339a542416c778847124e234ec9a08c7d179e3c4c70c8ca3193e4ce4a04930916a6332c46f8c8b2412454c6bb868b069e4cf47e187e9171e07fca629181230e4f9473d8ee91c2a3e9486093691d421b14a258fa91cce4d1c7ee8793235a3e7c32588e5258617a48f354759f964a1299cd2092682454c984868b069e4a84778847124e22ec4207916926d21b14a1193391c9251d484780e31e22478c7db862b1a4234a49a65339a6124a84778847124e248249a0915322d24da4a1186c5185e103c1a78cbb250a3fcc99c8bef1a52043c74c927f0d1615fc7bb830d260a3834977830d0b7204d46b5949ea60b4c141ba527fa4fe45dc2799346a8eb38bc2bf84f328ea4d1a65dcc2f1b821d64897516998de02549428a6317dd508e71b86592845512e36284f3275a139c867534186c60924969531ba4ca51827e1cc7d28f93ca66748e80a0b7482472e930920b63ca46638fc323fe4c6ca1b859d2682454ca258e8111be45a465d802728c23cdc9048e5d1d024a8493884711c32317478993d718fa328c64f90331c5e11e47ab83171a8e3ffc087907899774c2482d8f291f8647fc98d9437241239749a0915328963a048b488df1aee16745d88cc7254249c42388ef7081e30bc70c8c5d21b23c4c9eb8fff239631f46518c9f1f5240cc717847917b23d5c3ac8317018a32ec71f82a103724f7c6d091dd293d32eea3083fd1e6e1fbc7d093e51c2a3e9465d8acd126a237409692911d924ee46fd8e0d1bbe41ea83cc56120f1351e6a38aa3293d45a62ce86b7198e53127c7cdbd26c54d069048e5d26823a041b18f8f27ad4c6e9048e5d1f46454c98d916906c63a0298dcefb27ad3f0e82d92a11e5249c477b92091f86454c6bb931b20b63f0c98491372386322c727531ba86e2ae498d8fa9238a50ac98488df051a3e8c55c8d770d6e331c2388bcf1e2604247da8fdf1b3e38544c391bb1d3e1fc41fe8ca32322389c56f84bd21da453c8338e2526c950ae9eb8baf0fca440a7e1d309241239749788e811fee3c4c5d48fc2a2d345a47a251c3a7ae482472e930920b644dc7fb8e80a38b385c3f291c4a8974daca258f129e53416c9048e5d26123ca48ff8cc70d6e470c2ce93411d023e3c9eb942b18fa38bca62947ca8573ca498492091cba47fc9a08e8111be416c8e1859d17621adc6638ef71e264f5c1b18c7d22a65024a62947d02123ea423c84f319464d1c61594751c4a003ca158ec91faa4e3c71f87f107fa3b048a18e6b212a38dc46891911c2a3f7a84ac4e5212a389c47a935d29913e3e9048bbd18ba3e3c1249152a8eb30ac9d38bd90eb24a129a0cbb126822954a3a51c3a3fe2ec49048e5d286e4094256915323864c2466382492801470e7408ff728eb4d147894e5b9cb64332794d2091cba3ca464593d728ea09247fb8e80a8eb322c9eb930920b63bdc9048e5d22a650247d49475226e3fdc740547599164f5c04693091af6129c35b8cc724123974a1b8ab91fee41f47ef8e811b3e369c6da8e15051a31fc7428ec926d20ff473e8cab002646143d390329e53416c98486b7198e3bdc90492a11f1e4b4c6408f291f1e331c9048e5d2612500474088bd28e93ca68a994091c9e04247d4828d11be44dca1b8ab928563f7c7648e15271e0ff473e91910026389c7419033240a4d1c3d3847126ba3d5aa64d4c91e5144de14686b7198e531479c54759752338a6b7ce1900523b0c6b78f56a81348248a9940923963e3a978ccc70492500298dd20922a636b46bb8fb526364bc2869c6b3279630ac82f53258172406a82dd05b19164f5c6bd8baf264a50dc3f29102a64b4c94984905b1916) (ReplayFast.packedGroup 6 0x49c49428d9b177a3974a36932117fe048c70c92e2a8a3366c65d90349b37439c99e8bbd1cba51b49479320a1cf40d45d885f3185e439a72ecbbd206a397461793211b3640d4a288dfb1a76299c0ed8bbd1eaa1a04669926f1cb240d4a288d3b14ce3b04a144e5986c239643f891b52176501458090bd265e433c7178fae9b3742b409b8857181a417c7218ef49cb3299ca144bbda06a2ef4856945d1b3639625ded2a1177a40d47d1933519d63c0c8719035217a30bc75c50e3a54234545de93351e0640d47d18ceb217b334c5e98d3b24de42f25ded0351aca3cf28a9d20b287e45548a98bbd29963c5281ad035215a438c5df8bd4992b300c6d78115244a06c48264bbfa06a42b409b8bbf192a4c829bbd3951ac132568568c271dea330a81acd3b199a139c81a8f3d192a2f0493793771eaa1a0477b8fdd1a2a43341b0864d13ee4674779934b27ba38e43888e3ca6974c8469d94051c524e546b04e298f5a3c246f887a11bba509a9bbd03517aa3cf281acdbd11ee40d45fd87e524a940d669d9035058651b49bb93210a464c846d78bff1c3248b29bbd2a126ee3c0a81ad2a1206a38a4950903528da4d2c7818523264138a6714946d26422ffc6d78e19245938a69bb8f02a69723dc5fe8db3247540d647b8dbd206a39f499f934b20ce38a429191c69c531c7485551c79c9e333469d8a57206a39f475a93291bf24cfc9a59067238e23dc6de84e71c523a549598fa91ebe3bc47ee8eb10e3a42ac8388e491c8a21dc86691d11dfe19347138c6b0e7e450473d906d20d637249618e2f1c4a31fc4fa50359a76295c47b8dbd09ce33344fb90cd206a3924717871d21563f146cf8e4524220ff48ca8e2720d9419e7278daf1b523d7c7584e5b82464a12807cccd0fe23b0473e900f06c2396a5ead2a11c9e3b6c64a8d3b266a3c0c5339429198e3cdc760836117aa419c71c8e3d1c9e34ec53394291e6e1fbc6fd8c951d2a38348538d3b14ce50a476083611e6e1fbc1fe8cc71bf632547148711155e528c8569205026e35d46398d5b19ea4c9ca4b8f451806309c6458d851b324ac460184a714ae0a349c08fa91dee40642de922f101a350c05d8ca723214e067a28c03184e322c6c2938122c6447c5d793d71d2a3b4a6cccd991f52501c9c0916327da3a02853cfdd0d023ea49ca8eb111ca42248538e4924de055495692ab2409419e95991ff294642b461381371dea330a5ead2a11a764cd47818a67285239f40098ec106c23cdc6638dfb1db632547148bd520ce3f0c7ee90b1215a300c90285bd18e6366467a948911be0a3463f880d20661e9c6a150679c9e325474a86811f523d547e14e3d9d32185c7b24fc3a5424cd469d8fc31e0638f409b90ad2652334c93787e51a761fc479b8ec1201e1fbc1b094050c562c047db90cf1c6e38bc52b92f31c4e419a71ed2a1266a3c0c69d8fc30fca38f495093351e0634ec7e1932928ba368479b8ec10fde35d46948dc5249d38f6856926f19a64ca43f8900f280a18ac5808e3c9aeb51746d08c271a76501431590891c92330a5eace4f1a763bdca1b8681192a3d549598edb17aa4a847aa8d3b1a5238246e2925b0fe235d471f84c314ce42b47818c0d1b5648ea6bacf551aea4cd499494d297ab50143158fc317aa521472792a117aa3bdc3408f551a76501499a8f030fca32549598fc30c563b6c9378b0119a638f46ba8cf51d4237047f95485a15a309ca2e8da11b823fcc67a8d75290a330a71ecf371d821fbc1b09089219a36845fd925497ab393c9508ef70d023d5469d9405266a3c0c64a92b31f8604dc60e8c1f215a49bc5808cd31d4235d43f88ec106c22f5486691ff1d7344cc9974ea19c9e4a8477b86811eaa3c0c76d8c95256633d47f9933323fe50a46638f371d820d84a5192049f874a8471f84c314ce42b47818c0d1b5648ea6bad2a1266a4b5c7814dc59c9249bc8568c0d184e04dc2de905e9ecb35fc0fd8dc51ec9340e9098d03242d43be62c8c5b21dd53062d88cc91bd63f8e5c3901d0016476473a81d30f5a392c76b90ee9f3b4f8c90550239b5a2ac48114f139dee1a047aa8edb24154c265e193091e2611c499e927105224a3c5ff910e9e2743749058edb1eaa1a047788ef6a21f48b49718d951b26048c94280d9221e2fd48975309a1ba4c247898bcf1f3a43749058edb1eaa1a047ee8c5d0c9e3f8a984d3211db6482a789d0dd1e264c847aa86811dee3bc4238930919922f0c99e90dd24162f3c7ce94c1179e3e743278fe31b6a35d4046809520f9530679e8df722fa354475d8dc7298239048038f1b21594c269a590189e273b6c9055341999237cc52b94309cbb3254a2853e3a7c63b6a66fcc7718ea337a638d4f721ca43bc6388dcd213d3c965958c971e4a3dda969ca63250945b668c90f0a943336c8b694a0a4133d7c9af4e4f9da64a829f1cf811ea94a8695093e31c9e4824969814b254148269048e5d26822f3c789920926d6454a9a0d3411d01440659b910122ad45a60849168a683034c9505409981e47fc2358c2b034e41826f4cc0f0f5647c282dce2f1c721a445ec4ce58b9a3392950d2a120b63bc423892711bd250247af920922a64d0499e8e5d261233a47408fc311be332c7508fa920323f7455c92051d721dcc68a8e3d1b4e36d49b48bc1275a3ff46358db12056))) (q (q (ReplayFast.packedGroup 6 0x436474c52f99a76139ca5c8dfd17823334937903525f2509c72794b924de37f497c8d3b244e2f0474a903506c219348ce8f61205e501431591c11c523edc3af90190d023ea49ca8eb0a84f433468994050c563edc3af9437202a436474c54b9a97234ea817d145205d52e672794b9178233349378e95206a139ca1391a71c9e509c7aa8edb29723a5481a94811f524acc80c94231a4d469e80a91ff1fba3ea49ca8eb11be223943d691a71c6e1964a248e98a34f3af482287a10fde4eac8d35481985e53ac89993252679509e81a86811dee40647ee94231a4d52e681a94b90d023bdc80c8fdd2846349aa5cd2a11c9e49bc5e08d3b297237dc7aa94271e054d561b08f6126a9509e9bf93d11d661eb49aa9209170e377480e9426a41337dc47293551cc3398484452279c9e3a5481a8bcf244e48247aa86811dee3f74a118d26a4134a849048d3b178249bc76d94811a7649bc32c8e0d1a3e27dc7799045283237dc97a4d1f9c9e4a8469d920924de2f0432c8d1f1e063f6c6938e0d1db6139c6668e95219a433c5dc84f3280a30d464c8ff31f5218648ba5481a9023b6c9058d3b09ce2f3c5e08ccd289238dc087943f254645546268c7d09e645daa40ce991dee47fca408e4f1762482c5e78e951d5e4a8c8aa8fd7196e034c7d454819e0650a4a5c83fd1e6e46d497a8f870fde38a4a025227a86e406480a8681185e3d549af8edb21b22ec420791331d324cf49138e4f1c1a2f049378e951bfa4ec40aa87ef000e3af49958c9d22ba3ea430c8cbaa44f4c947d4939722aa4a8c0698c4ca64b3f5c94792ad254551267b28bc124de38e460989131fe634a47049448a5eb393c97a8e4f206a4e5475886811dee40647ee94231a4d4bd674a8fa925663f74a118d27a06a40646938fdc98132ff42a5923d184e0af46048a1920994826882875f1bfa3af43af910524de0b9c69d862b1f6e1fbc9d5932a9d7b33349378d3b280a139c6948e09219a3af48434ea59d4a45547eb92089a4f4bbc9a18d3b09ce349c69d84e7199a4bd497793431a52382486689f71de6421c8228d9f1bee4a849e88f5f26ee2ffc7819325244d349ea02862b1f6e1fbc0038ebb27563d848d190cf17e23d3c8e08b1309e64202961d2a1232a386c3d6937727a23c0c9738f5ea5eb4bbc9a18d1f9a7637ec85e93291a263cdca0287ef1a3d4dde9bb93209f033a647c04bb58e2e503a9d2cd8f05360ca4a0251ef9b1e354476f933ca6db363c6fd8dd51c0234a46918d0d1f26451a9a1d26f215a300c7248cbb1c9249bc85686b3185641849a1927108d64a129a1d26f215a1acc7248c151826386482953099d2a393a7c4d3091f11363e79e8d8f24de42b4613927124de42b44f18e49297a4a146dc93a8a8c33ab464a8c2922b9486e89b8e809b1f3cf46c7921b24de42b46018d8f1c92278c6de8c272156417c04a85d50f5648b49469320a43749bc8568f3d13c6392476d8cf5187233a47408dbd21560254a2a92aaa75b30ac359905e9b1f39249378d8f215940363d5905e9b1f363c9d4526fa4de3cf480693ad264236bc7248bff1c3248b2839c9bb20e531be1a88fd0a75b4a849d68edb187233d4806903519d23a046378f0324364eb45e98cf511be51847608e7d06c2004c74190351a764d0c71784f3202a2ec4617936c98df36cc1a8923ea75b393c950900d1c9240d474a933d275a3cf463791ef277a4c847d490191fba44140b3830d274a393c9509035201a3a54724933d275a31bc66691ef277a3ea480c8fdd061a059c88293211e7a34b4695915d176a36ec3268247228239ec69d8c2d25ea44bc7818e3914ae3d0c8ca89e125854e969d28d231a4e34eca4083611d763b04a4f8de126523c0c6d98351247d4ef679e8daf17fe386491651efa67a4eb48068e4923de3b6c7aa93210d023ab477b8d1b22ba3a644898c2d277947be9508e49201a4cf49d68c6f23de3cf4938903526323bdc80c8e99220a36fc79e89bb1f5a3ab26dfd3211b7e36cc8338f03267e3b041b08ee71a7536fe95089bb1b7e059c8828ccd21563b441a894811e060d8452b8ec125d6325c75a8f4f17e2454c3c394a5146e35e483e53199c9e3a547d48daf17fe386491651ef9c9e3cf474a91ff1fba3a647d489bb1d5a3eb68ae89131ec931be727933d275a3cf4938900d1d2a31bc7f992851a463eb48f78f1f1e964c849598fa91db64c6481a901917a637546668f3d18de3fcc6948e0124e245a481a901917a6333479e92eb0b3a1adc5d887f107fa3cdc4a78d3b22122f841a78df9214145a68b49153192e37e46e787f11e6e43cc6868c87228d4c667bc8e98a2d345a462e940ea3df4cf49d68f3d18de49c4942900d23d92ede45e940ea3db4a847a5923b26423c0a5f0d20b22a645545f091ed1d014426938916918ba503c5f09108a47736cc5fe835124753eb669493ad1e7a3eb48068e491c5e18a45db8f3d18de457478f91ee976f2edc98c8e4f254240d474a8e3f17a6441480c86811f5250447aa92451e0617546028fc518a2406a5dbce4f1e7a350c5db92b2a3df393c123918b1cee19348a0836114aa38bc81a8e9517763d2c99092b31f523b6c8f790190dd2432409a863b1e9e2fc48168f01294943261238e7706c2432486382af015e32c45f894a49f5b3eb485b933ca06b40d425690e728a2) (ReplayFast.packedGroup 6 0x34ec5e992269b0b3cf461389e31bba30ec81a90190d023d5476d8cf524e252f49424ddd9bba501469d8d851e7a37cc66791ef19b6375481a8a57265a16c40e98e6300161f845e992651e6e47647c990ad2032340c7259147184e4b2c6328ba50d32300c5f68f5d27a63ada6eece4f280a34ec79e8dbd1be647bc81a8ddd14ae4cb42d881d31cc62e1c1f78e3f17a633fc932901d215a46646af943720323bc43408eb11b52270484588771dfe24246a18733101a3aaa80ace99252d415681a9055202a41cc9508b9d1f0240d482a90190d023d547818def215a405461591ef226634ec99e8a671f06398c99c8e52a0e741cc79e5055973a47bc66490551e7a4bbc6fb8c951baa4b1c75f80071a762f849a08e630ebe19643f891511fea4c5c6e94c95a542325499e8f831f023c0c7aa86811fba2e7482a8f3d25de47bc6f790ad1e323ab49508c9524e23e047818f550d023f7477b90551e7a37bc8568e091c1a3fcc74c8ce5277d3ab673093391ca539866fb91c10c56398264ad2a11bde42b47c08f031eaa1a047ee8c2b226541569508f8120aa49945ce8df3192a2e746f98def215a278c8f78cc919b63cdc73e800b1d5a48849968fdd033e171487d8681187634a48788ca11bc64a1461394bc992b4ca469d50559e063d543408ead1fb92e766f790ad184e393c6f790ad1d2a40d45ce90551ebe325479e90551ebe37bc85693431dfa44cc9385343a06a4154340901925de34ec77b93431bde42b4a768d4325e617a44f091af11ca1eb46f8919521f2477c0f09089233a382471490fa973b40548ff8fdd0d023ea47aa8edb173a4a847278c951e7a3e047aa8f031db637bc8568efd26463ac49a892ad187e1d7c32c92a31d320a445d793c2987f37bc8568c951e7a499499f8c3f07fa0adc77e8c03266e3b4471788e520c24ccc97d53379bde42b477e9265267e4d4476084e51e6e1fbc3f89337198e3b4460f90451e9a503c9b693c11fe52e769388cf518722e749438e8128aa4aaa61fcefd180644ac8268fd5250a06c461f92bd0d964b8a999c5e913c2465264acdef215a278c64a50559c9e4a849a18f811bde3a5481a8f551db63c0c82a90731a763cf45338dfb28523cdc3f78be12666393c74a875f0cb252048cf5333a0323bd47d44bb5a79a069c5d6905117ba2ed282acf551bde42b481a94ed20aa3bdc80c92f31a85415682a8e4f1d2a3ea46f790ad18064ce49d69285183e4cca82ad13324e14bce9508f811e06499466393431a76295c4f085e920e63cf46fd933125e61fc479b94050fde34a470493dd17c241543af8659194a374a839cdef215a278c7c74c1794ae3b427c0cdef215a309c7c08d951bde42b42a58fdb24a92f8669d8fb7210e18ac70494049f0337bc856854b247d44268848f651f0144269508f551e363c0a963cf611d824b1a756cdef215a278c7c752f9992e4bac8a94db78a464ab27bccab1281d489e9378e631be650148da93289bdf37bc6c28d3b244e3cf493790351ef23b6c7aa868120323f746178bb119ba44cc7f9933d236a36da7bccdef1ef24be469d92271e7a333481a8ead1c9e37bc7bc92f91a76489c79e8ccd24de3a54617948119ba44cc8848ff322a62f848da94631f513ab680a91ff1d5a305c60992ab19ea30e48399005069e4bac74c8e811d824ed2756ce4f1fba37bc97c8d3b244e3cf49378e95267a3ab4a028ff31cc62d749de8fa89b6f36dc9a093209d5b393c7ee9035202a37bc97c8d3b09ce489c666926f1d2a346c6948ead219a3ea41b08ec1268137be9508def25f234ec27392271e7a333493790351e06401c7aa86811dee40647ee8c2f19ba43645d8840f22663a647f98e0f1a524334326914124b62eec71c905b25da2f646a18a5513c243226dbcf3d1b6e2ffc8248e65025a40f26f7d2271efa3cf27bcd2a125f234ec27392271e7a49bc7bc8fdd0d023d546f78e4f1ef23f743408f551db652e497c8d3b09ce489c79e8ccd24de3a547628ec106c243348678d1309e650147318fa91fae148c6a59077184537be7818e4f0d0236f46668e9517fa36cc6378f3106a23f6c05c8eb124aa406c6f78bfb1f524d548664f79a5424be469d84e7244e3cf4666926f19ba30bc7bc8c2f244e3cf466e94b91a7633349378ec5236a44cc7f94f799ef24b045d8840f22663c0c80392711fe63d549428d290d0247b48668ef706c2193475d8e99193a3fe499d8e0f05ae4934a528e3914aa2f62a5cd2a125f234ec9138f3d24de40d480c90150d0233746178f5524763c0ca5c91b522663fca97ccd3b244e3cf481a8e3f10ce3e3c80a54b99bf24ca2913cccd24de40d45e09227297237f460d8d3b09ce4be41b792d91d7a349c226812f0c56533c86b86810fde17dc0f09437202a381c7aa8ebb185e3b6c86690cf197e3304717881b113a350c95f836f1bfa38346e7925921461e8421e9198a57f3a645c592bf25c2437c74052f99a76139ca5c8dfd244e2f04666926f25f21fbc00385f71d7646748a290cd197e33046899405241e18ac8eb8e0d1b9e055492c93ef0f5a1e8402190aea3af393c97c80071ec249bc69d84e7178233343f78ebb219a344ca0291c10c5632d48678f37285247648eb81e12972489ca13875f258601ac27993ab1a4e343c6e392190d02520c34c87a128dd509e81a9437202a)) (q (ReplayFast.packedGroup 6 0x4af67f992bd12263a6477b86812906152c7f74e61a5de34ec78886591c6e47bc6ee8e61280a34a49ee8e391ab241549778d3b23de48246fb8cdb1e221d7c32c8e61280a536c6e99259197a34a478f8e7b22821e4c9d281671dce139c7cd8361048e3aec7e98ef31ce2468c73b918b22fa1484844902d1a16421486194591d05356688490ac9937278464d5357a3de3c4482a8d1502ce4d5c1b08f611d7638248e090fa9e23415497791ef1bee2f842fb8d3b0fde3c446ac8f77069e309467a933d1f063fe47c4933b000e3d845cf8ebb1f7e336c6648ee72382488485694051ca614846138d291c124e9c7c98e2f0f5632f481993cc984b415497791ef1bee2f8469d87ef000e3d8475d8ddd1db6401c7739031215a30946b04d59a5de47bc6fb8be1000e3d846ee8d591db6401c9bf90311ac1356697791ef1bee2f842fb80071ec23564345839901a64cec96692a123de377482a903123824f44a0286811a524f7477b8e390e223a640878f649ab3415497791ef1bee2f842fb8d3b000e3d843f78ebb1e524cf47c18cc91dce470491090ad280a394c0cf8c271c12536c9d387ab29494e969508e431bba4e9478193211bee47bc6ac90351eaa1a0480c92ef17c2072c3f78f1123aa478c82a8a15200e21f453b890f21de52949668dcb2126389497b53a59c9e356472190551d2a40d49d290191f5237dc69d8f1b215a34545e0892d2026335c9019404a74b4bbc6ac90551a764e9478d90ad1a2a51ca6f8d2a11bba37c49e84d59a542393c53f85671c863a5481a90191f5237dc6ee86811eaa3c0c82a937f1d663c6c8568bc11a2a335c4968d58a8e751cc89f8d051d7652ca721ce431bba401c6d58c05203602e49734e439c8642b45e0905524de40d47eb910f251e1fd499e91d1198633649bd945513ee4aac7798d7711be3ff4345907d289a50dc71b8ef11f6e3bfc29b8d3a9987443c9478f292679443e7eb91d11c322ffc91651d1a542390c8568bc124de377482a90351b56368c7818d611eaa1a0480c8ccd0776390469d89f709ce0d3c47291d09faf33d499e928f24e22ffc7eb940f0522443a721cddd1c86330c2a590071fae3bd461c92a11c864a1c77a8fd71986308469d90351bba152c7818f550d02406477b90071c7e415467492f918fe15fc8bb8e370ebe19649518d6922614be67218ef51fae3a0479492f924f130e667a940f25f335a493854bfa3963de49a44cc39c86309c77a8cc297a7145c5e94e5b9e4643ba98cce291a752f4e247940e9bbb377482a9035198e2f4c98c8ef72032396c9908edb297e4cf49388f8325f231fc61c87870afe0ff47608e7d06c2004c85e9033215a02bc30a8c03184e350c3998fd4a5f3377472d93211db652fc99e8f8324e240d498c90191dee2f4c663905525f21adc9758ce90b3a0ff47608e8109ca0d8485e90ad180633946138fd51c5e1ccc6a18135211e40dc71b8e25061a3a6469d8f6527fe34d499983690c8607447298e4528722b3489c52f99bba396c9908edb241643745cf9035263240645e98cc7279a4dac97c83fd1802377472d93211db652fc99e8f8324e240d498c90191dee2f4c7608361217a42b43d58c27182e3f529b5d36b1fee503a7eacce51faa41849d389e3101a394c79e8ed11a8618ac9994e5ba06a4c6480c8bd320aa2ffc7eb93951cb63b6c6b0933f0fe20ff47608e7d1f0e0d8400992f1217a4ab48569207206a4c6480c8bd3272a396c76d8d61267e3b041b090bd215a415497892ad1e460ff415b8ef71bba33a42ce91371d023a9460a8c1925121e0c9fd8d430e66203481c903b1c22389c8745039a16a40e2752d2ad17fe49c46b48ea50f064fec6a18733101a309c83052079ff24cec9038e9b26763fe49568ded056e331c5e192cf287e2cac90d8c13182a1eac2cf9052a437486c7404e9ba4e235a4a1f8e9b1656499474087ab0b3e4b8c0d8812328e949966f682b7198e486e7e38cdf0a423b5c8a34e5b9fae40d498c901920aa396c760836125e242f485694bf24e235a4a07927919d2486a72dd035263240645e98cc725f24bac9568cf5251e4cf2a5fd0352632406482a8cf5226e3ca285ed05524de2fa2978ce4917d23bd298cce4f1bba415474a86811f523d547eb93951db63ac46f693191e7a4bc499e9271251e42f47278ddd1d2a3ea4978933d251e49c498c8f3d0d023d5476d8fd7198e415467494bf215a35a493c93251d020924a0050bda81e35a48568d15217935a65ff8d690522365497193c11cb54bc672793191e7a1a047aa8edb1bba3a547d4905519ea3ca497894bf250e4aaa98cce4f1bba3a547d4852326312f4e7278ddd1d2a40d471f8bd324ca489c85690191e7a1a047d48db71a9651847aa8fd7267a3b6ca0792ab25e23ca261cccc70f0e3ad452b8d3a9e5333d461c8f28a1a34cec3f090d0a8cb3704a324bb5973e482c86e8bb49f273fe47c94ddd9bba489c6f98ccf1baa4b2c8f78cdb0fe23cdc005917d238245446948e09262e3e4a965d4291a753e4e6868f932291489e5338d3a9bbb3cf46ee8d1b1876489c85689e3184e4b2ca5e8e531e5a304c60a8f3d27a638644e09075012a4a32965cf3d244e42b49658c2713c637746948c3b1a3634ec6f98ccf19b637546c281fb26821fc4686933b228e3fe4a5e8f931ca6383c80a8f2ca44f) (ReplayFast.packedGroup 6 0x37766ee8fbf029637727dfcef105ae537c7df8cc91dee1a0499a8fdb286e3ce48ff8bb1272e3d5476d92cca1df152c72a4ddd9bba43bc73a8ef11c9e3bdc340909922f930be70693b09bbb3bc46ee8bb11c3a3bdc34090991eaa3b6c60d93351fb630bca1b8c41291e4a8470e800b07de390c9e8548fa062193ca475019a10e3edc7048e0b22a218ac8ee4ddd9de2393c77b8681213237747788e1d1dee1a0480c8deb1bea3074a4750199de2067c6648ef70d02488400587e1170e407480c8ef11d7647fc71f8c1b1e364f6c8a792a11c3a2d4c73953db9a7a4f6c8ab50198e8250da6eed0ef1cea45f6818946ea133392472a90991e8939ce9e8845111ca42ba91ed04d1c7e332491e92a11de233248268e3f1dee1a042538e731caa3d547818df31d520ff479b917d194e34f47868137233650da739cef11992413471f8ef70d0239cc0058f3728c63772739d2a124a63d54781523d9de23bdc34094df29063cdca3154a591ca01c48574d7d9afa3ffa826d04d294a354478d8e54a94b3d848264d51a5423bc470e8ef70d02052c8778e7520623fba7b0cf611e3639527b0cef11dee1a047b08f551db53d865fe8f611aa252945d4923d1c32217c85c4d5197fa35445fa8e731e893d866cf923e9aa33bc4950819f1992387477b86812442002c1f78c1b266a3f6ca1b8c411fde390e253845127ca4772826cef125423bdc340904d25423bc477b86811c8653747aa8f029c873c7c77892a11dee1a047218e491caa3d547818d511b05390e7788e231dee1a046ee8e431de22f2435b8df31992129c0cf922100163d8480c8f371a7a50c4a3194371e1a40a43f28cfd22ae4b149b0945d1ffe32d46d08dc127f23d4a721d4df1e6e500ca0f8f551db5413682694dd1eaa3c0a826cef123fe41347218e491caa35446c14db98016537c929cdf3199e494a826cef125423bdc3408f551e05390e77886b71be6332477b86811c86537c76e8f371d0250c460094371c323c9a6c1cc031b06309c826834908d64a446dc8dc11cca2e9492a4d518e3e354434d91511e1a1fc453394289bbb3bc49508ef70d023d547814e439de21adc6f98cc91dee1a040cf864f2442002c79b8f5528623b6ca1b920b1f46358c6a9541f9de22f2477b86811dba507c96650199992002c3f08f3728ad3bc67788bc988e240d69509035179240643408f551c863cf46ee8f7d1e052f265e49055215a390c79e8c03247649c406993211b5e045470c922ca4e3415485692711bba3c6c8038f28979341548568ddd247649c45e18bc91e36401c993928502964c84a5e824925454a1682a90ad1bba3c6c8039055215a3ca493854bda0aa4a1a938ce431e7a278c9388c27297a4a146dc87b7275148ee9508e431e7a377491d8f02a0ab415478f92a11bba49ec7818f550d023bdc803920b1a763cc4882905502ce34547218f3d199a3b9c1b0864d13ee39c48a08e7b1e3a423499e8bcf19023fe4a3e8c9b069e38941868f771d3206046bf910317523a0493c91551b6a408299ecd3b20aa3b9c75d8ddd24f6401ca6f93272542377493d90071e064cf47eb92a11bba49ec7818f550d023bdc82a8d1502ce44147988d3b1dce19348a08e7b13ee3c7463f8c9b061a3a647218f3d1b6a0c9c6bc8e1920f93f5e8a982d71fae4c8299ed2a1267a3e0c9388d3b20aa3b9c1b08f611bba49ec7818f550d023bdc80391051a2a390c6c78f3d19ea4c848188d611b524dac6fa8f91280a394c9698bc715de44d474c536b9bba49ec803920b21ba2e7c9e6936b22a5423669d90551dce27dc78e83611ce219346ee927b200e3cc4882816717a24cec84692791f9e2ebc6bd8e252205423699d928b069e3f3c7408f771c4a2ea46204c9b9936423293dce431e7a0d446d9923e99eb482c86e8b9f1c863cf467a93cd267a412493d4f31a54234ec71b91051c86363c79e8ddd20aa3b9c2738361048e3d8479893251c863cf46de8d3b1b660d445fe8c6f215641c46248e1b16ba3914942919524e20d3c67a53259e064c94666910520aa33d4a798f28a64b4cf493893251b5e36a474a5325a5a63d543408ef71de238dc7988e431e7a36f46c790ab20de30749928e431b1e3cf47a58aef1d294c96942912f1226036474c8a030d3e4c9477f932110ee390274ad3211c8340c46b052d39c863cf45ae92d29e63390c79e8dbd1b1e377476d90071b660d4479890ab1ac2148c81893209c874a847218e41264237747818e9524de30248564e959c9e4a846ee8e431c824c847818bfd1a7640d474a8fa920324acc82a91ef0cb23a647b28e391826244c9388ff3250a34a49ee864d1dce42b42a58c2719ca11ac82651efa542390c72093211bba3c0c8f78e4f1a7640d47218e951c823ea480c92ef1ebe415477389f71de637c45f051ef981242b27b2ce371ec9390695090551c8242b468a91ef1bee2f047c88ddd206a398480c86811a765014704920927a139069508ddd206a398480c86811eaa30247814e61a3de37dc73087e119924884710864d20aa390485691c10bee3c4432c8e3725de50146138c3b1c1242247229109182649c4672928508d64e9c3219138a21337748844e61a5423c4432c92ef23de377469d8e611b4238241369357280a42b48e081d300162e1c9d5901d1de63fe499d9319257a377467a8f1b200d)))) (q (q (q (ReplayFast.packedGroup 6 0x407476b914718f2392c63b84e70bd234648ab8f57271a47fa63bc7e1228e31dc63a83ef1bd6332466d8cef22963e846ec8d5ca98340c4a60800b0fc23aeca344df7a85241347c490ff0d0237dc7248e551eaa43bc76d8c27201a2e7c91482d7247937de6fb9429209a301c9e68c1f18420b5c6d85019976240626d8d0ff0d023324868923d1b622fac70e937f26de386c6bb939717e62ebc8918d551b0e35cca3883ef20614f368269429180e4f34a1490ff0d0241346fb8cc921a23b747408c0726be307c6108e231de235f47794e239bee33248688e2323fe4a0c3af8ef2a79b1d04a1b4ef1975a4062779d0ff0d024dfc6038e3f1de540662079396980f301c91482d7247948a66d8923e980f43fc3408df71992434476e8e81180e48a46c98ba91fb6440a779ccc91bee3acc910800b0fc22e1c7799018a1a7300c8694f9d9de23e72789cef11e254f8e77893e325c12e7e5cf93cc974f3bc45d34e4f9c9e3bc47714ef79de23d1477b86811eaa3b6c64593d725c23b4c74092a927ce3baa812cef120493cf67278f531e7a08548fc52a19fde4a829e8d3d1254135ce7788d7317893cee7788f3aa8df51bc7274e9fa06a3a7aa43ce4f1de2521a84dcef121354ace77892b31c9d4a0e5e49282a8e351c47274fab97923eaa9ddd3bb25414c465cf93109fff2f247ff51ff9de247fa7f8cb9f1fe143fe7788ef69e073c0c95052979de24a5a7abcbc91ead50de77894369d633ac47274eb39d66393a83ecef125423bdc3408f551e0550a69508ef1209a3e2477b8681285238fc83e92a11de250a471f8cc9209a3bdc3408df721fe392472a8f550e3e1a6c7818f4f026e50dc94f8787242645443f8529f9de23bdc3408edd1d024a7c8ff940919764e6a87fcef11bee38fc6648ef70d024344a418c1b21fe2f5c6648df719b631fc6eb91c1266248825ebcbd7199237dc75f87871c1a484c3f88f370016470416b915f1fea454287fcef1184238fc6648df71dee1a048688edd1d0243fc8ee8cc91bee434479292f724794776a1b8df721a238648ee507d9a7a3d5476d8f031be641f47248e551bd23b747868c1d026e295c994943707fa4eb48898fa6a75b4eb47408f95179239247e380af1eae1ccc6019060a0fb3bc46f9904d1dee1a047aa8edb1f4e34f471f8cc921a230747868a572652398c3f88f371d824ebc729894f00160d84910946922ae04dca1b907d26724b6a83ecef1199241f47788ef70d023b747408c0f1c3237cc6ea8e2319b634646868f93228e35246428bb51656427c71b93cb0f5641fc6299060976b3bc477b86811dba3a04607923d176a507a83ed33923fd4eb660787ab20c1444e5e4846b101a394c7ab8d2b26653e568ff8c0329c52f5e77882d7204a48f294fcef11dee1a0476e8e81184204dca1b8f2525ee48f2a14d2a11de241347c48ef70d0250a47248e551eaa3b6c7818dd51be64a7c7788ef70d021c7c34d8f4f1dba2f5c7408f95138a444ca1b4f958e3e1a6c7248f9518064eb294fcd3d184e3c3452b8de91dba4034740929f1de2395477b86811eaa3b6c6f48cc919b61fc483e8ef11c9e0ff476c87f11caa3bdc3408f551db637a46648d1b1a5a34c47a98e4b1c320b5c6e09147247a4f04643940f288651c283ecc83275d4a7e9a09437180639a2a14d2a11de2413477b868128523bc46648ef70d0237dc8689483253e2714a1b8e1923ba0b5c91e8ab91aee1f9483e91031b2a42ca94fcbc91de2306c6ea8cc91bee336c75f929f1de233246fb8ebf19b64ec45e48c1b199237dc8688e231e4a38347ff8bf91f7e37dc6648e7f0f0e1484a0b9212a76350dc9d88c7f1bae47049989220a7633bc46ea8ef70d0237dc868935f1dba336c74093b11de22f2477b86811bee434476e8e811baa388c66d8fbf1b9e402c7ff529fa3fe2fe47ff8dcf1c1a409491e54299a7a3d5478194292052455c78681b9286e309c6018e68990734946918f92a01b303c8064f4f9e9e43f27cacef123fe3e5464194369bd32e7c90594cb0c9e052c8aa8de9279950a6778904d199237cc8688fa71a7a336c7868e6326524ebc72987f11e6e3b0473e800b06c24884a349157184e50a499c91ff253e17148b652db9de21e1c8ff929f0a424b6aa14cef11dee1a0476e8e81181e1eac62551dd9de23bdc3408edd1d0230044ab908797524142706ce0d0cb2421c3f78f372852477287fcef1199237dc75f91ff1baa3bdc34090d126be3b7466d8e8121fe33246fb8ebf1baa434466d92c7000e52846ea800b0fc23cdca148c9723ba4064705865922be4962a50d1c124421094a188f37025652846a490870ebe159c84250ffa76250da8a9d1dd001548f67788ef70d0248f48a94c839baa37dc664878724264e8464194a0a663375421285c521fe4cc26ebc00b1bae3cdca1491dca7632f248058fa31df63ffc6e78d52a1ff1fc473e914b1a3243fa6ebcd171bad373e7068dcf276249642fb4f25938a37546fb8cdb192e1d7c59587f11e6e3c8c792894f18e229dc6868c7b10ea2fec68c8dbb1a32345c59581ff19be323c29c914f22a206e46838d0f192e0ff476c8e4b0b6242026ddc7f1192e06e44e28525065e3c3472b8d3d1b7633745ae8f431c7244ba7dfcef11dee1a04a0f923d9eaa3b6a826d04d1bba48f26becbc91c6e1d7c32c8d7d1aa5) (ReplayFast.packedGroup 6 0x44be8ab90ff0d0241349848fa917c63ac478f912f267e3cdc3f783fd1f0e1fc460d8bcd185e453c8178e2922a144be91e915da3963174a0750519f062ffc87f868117c641447588e53056e45747dd8215269248f26cacf79247a4e7c3f8933b292530a65ff905125220854614922d270e3654a078bdb225d3de68e58f789d8743fc8268dc126123ea483e8681289e3b0c69e8f551db63674814915717a630ea6ced0ff0d023b0c7aa8d3d209a370483e8d9d1f1243fc3408f551db63e9c69e904d26123ea4a278c0b23fe331c727933f0fe23b0499d8361291a30ec8ab8d15219a0b9c6708d089877302c8289291187608547a993871756503a7a9cf531e7a30a491692e3025a4ee2828c12312be4b8a761cdc11d8641f25eecc0b056a2f7415a8c0b20a12f765ee940ea89f3e2487f86811d023b74736944ea0a3123c8284ec3a09a3b0c7c490ff26123ea43408f551db62e7c52a8c889d873e2487f904d0d023b0c4e28a6704323d5469f8edb286e2e7c5d48ea7174e503a761cf8921fe1a047aa8e0b1db6393a6cecf8921fe4c247d48edb173e393c6ce9437267e1fc4760933b06c252347618f57219e2eb461581a71eb5433e8ab86e900d6433a644cbad19123cfca074d9d973e0ad45d68c891e7e503a9bbd3771c17331c8ff8dfb1baa4cfc3f883fd1e6e3e1c3f78e0b229e23947148d9c9c174cec7058d171e123e4c70091509c9f43fc9848fa90d022e7c7588e4f2952503a6e0d0ff209a511c3408dc117da370462d8c59209a537ca0092d10fe245246b192d11e6e1fbc1fe87f1051a1adc6fd88df183638fc89b8ffd286e329c65581372322455c69f8e571a16341c7c18c33195a394a6b1cd6323fe316462d92d10fe2452479b894f0fde4a2c5d890ff288e4acc7ce8bff19f604b4a754d63a86e40941248f9d23fe358c6a95401a1fe1a047aa8f0297db34f47aa8f031e1a4acc7ce8bed2802412c8ff8bff176233ec09694ea97db1adc663904d256634f47868fa718b6316487f944717da34f478690230d6e331c71f8c5b18b2500c3f883fd1d823c8c8a48361094e16547fd919b1a0e50dc09b8f4697db47fc5ff8bb11df633eca018bed069223bc3f883fd1e46452476c84a70b2a3fec8cd84bd0176341ca1b8e9f1eae1a6411194e100ca318aa70d0b529c1412e89b8caf209650da811d04d256643fc3408f551db6408c9058e80a9d753ac9bc901aa9bf537c71f8c2127ca316462d92d70fe2452479b87ef1d9630bc7ff8d7f1dee2ebc8814ecba1fe1a047aa8edb1f3a4acc9498e811d9637449704d9d9b3a45429f2c59d18b2316c96b87f12292129c1fe8c1b229e329c9f254dfa1fe1a047aa8f029d9b4b4473e801318b2316c3f8914907fa0a3435b8ecc9df73e7482692b320463b7c7404dc19b8243fc3408efb18b6316487f904d0d02537c5fc94030fe24a748a44bf9a1fe1a047aa8f029df73d5477d8f02a51728d42ca93d89a03455ca1b8c2b10ae3034625905f042a4a426e0d0ff209a511c3408dc118b6316487f904d288e340496887f11e6e45243f7928b25a2316462d87f104924522945d28b23fe2ec45fc93631ffe36546d09009204a397c7d48bff19f604b470c92229b833d5478192b317fe370469e8f0d226e32bca1b9157184e44aca2e4dc1a3fe2ec49b18cfb1b2a04b470c9222a25744ac6e09290a803332c1249400a01337ec4e29008a517306c9688e7d00263cdc3f783fd0fe20a3435b8ccb11be4a2c63f94372066329c3f28e2f2322389c9be914f209e342c71b8fb69d9b332c46f90ff0d024a2c63f90331c32329c65587a7230a4acc5f18eb09a0343fc3408f551e053bee35b8c5918b63beca0187f122923c8c2538ffb0b2a3b041b083fd1db228d482692b3198e34f45ff8f0d069e340405d8d07286e3d5c766931f22ad3b3661388e3101a3b3277dd04d256643fc3408f551db634f48118e8124163c327d1cfa31df6354a905d2b30d6e331c90590ff0d02517c9498d391aa64b34a188e4f094e0ff4228919aa0472ffc87f86811eaa3b6c9058ecb22aa4b848118baf18864a4294eca3528063cdc4a785950fde4f64a1b87e50d6e0ff425391911d820d843f8929d26fa47fc3f78cc71bfa306c6178fff189e4ffc6168e5722ae528c7864e579cae453c7048d0b2111537e87f868129be402c7ce92b321fe1a049f186b71bf6331c2538c1b28621fc41fe914f233611449ca8eb0a7c750dc94987e51d024f8c7658dd0a63f433465a8f73263d37465d79102a01743fc3408f551e054a762ca8dfd1eaa3c0c51a94031e6e253c3f793d9253a3bdc70c927ca53b3ffc0aa929ca7b337f43af89c527b1385ea1b8dfd1c2e2ea48058ba71ffe37440aa909ea9bf537c76e948326be521c79b8e81198e37ec35b943125253b7e5d88f3f1aa636b4347939ca527517c5d48ba71aa5413687f8681209a3d5494b92931dbe2f0c9f194cb24a63c0c6ee8d511ec1494e6678db924a63cdca2b87e0a09b3e2487f8681209a50a47aa8edb1bee392472a90ef245248f4613900d05ae2e7a6fbcdf71a7a50a48268f0d292a38fc60f8c210a96455c87f86811c3a193ca60946e9c3b387487f86811b6237ac9e854959bee34f47868cc9209a43fc34094291c3a2ff4a4a922925423acc91e90311bd6193c3d68fe300161f845c393af23b2)) (q (ReplayFast.packedGroup 6 0x333c66d8dd5183634fc52b81b926821fc41fe8f371d8245fc76c894f06d6343465a8d2520b234b46958d31266631b27d0cdc11b7a3e84a1b88f727e61f9492a8bf51f3a500c3278e5a9f3b3e746908d529af735ec6e08dbd1836434416b923d1b6a4884a1b849722a623dc8558c4916ba4b248ab8e631e19434687f86811eaa3b6c6f98ccf1af6434494b91ff289e3efca358ff7286d4b269648f82a2a7391c4f18c27180639a2910d1ff1be6333c6ea87870afe48849a08d4d22a63dfa7fbcc0112ae3fdc5db9086a8d7333c6e090ff0d0240c4758946b1a4636a48ff8df31e6e3b040058361265a2fa48ab8f831ca643ec5318aef1d2244d47ff4d23a6823b1469f546b93c6309c806c9c1201935ee6678dc11b7a36e479b94631a3a500c71f94370fca4fcc92a8bf5220635ec7ce8d52a44331fc66d8cc90fe23cdc7608e7d0016004c910932d206643f452d946aa28f253c6864f93a29e2e3a686cd0d1f26451c69194f714064192731cdf3199e0b0c7319211192649da908ca57242149de6f98ccf0fe21f8493b5031a0620adc9ea800a9f43316c62c8d1d0fe20ff48a484a7194e466c60d8fa09b8343fc6e0904d1df64c247d4944721fe1a047aa8edb243a503c70c8baf17d53bee6e08efb180a43fc826944719722ec46d58cfb025a38649114cb9997237049128f39266a50da912d0ff1f3a370477d904d288e48946e08efb224e3e2c5fe8f6b28a548966a98baf244a1fd45f55225980a36ac91280b925cd3ce666591ff18b6316479c87e90492464a65ccdc11df643fc3408f551db64134a238cb925c22ebc70c8beb980a36ac5f59223017204b47e88c1d1cc932e66d58e81175232e460e93529df741349594dc1a09a370477d932321fe4c247d48e4921fe1a047aa8edb17fe386491693871b264e8ca075323a1fe413477d93091f5241f46e08e490d022ffc9918ded21fe4c247d48dfb297e39245ff90ff0d023d5476d8bd3270e4b8ca078a61175642e2a5fd4bf289d37b67aa8edb1d6237b4a5f944f17a64e1c91692e3281e04b40918bab23424a4462393b8a97f47fc63f8e4926462ffc6638dd521fe1a047aa8eb11db60adca5f923d1f761fc41fe8f871db238649718e211dae451c7258d2d22a238046928dda9df7370477d92932862237c35b828d209a4acc62d8c591c9243fc34093231d6237b49c787f107fa45247c383b108a242bc8c88d0b1836453a77dcc5b18b23704724904d21fe1a048ff8efb25aa0a3446f8ecd25664c8c758938f0fe23cdc73e914906d6004c2ae905ca5ab392496a8d3d1f4e38fc8148d8322ad3e9e96a90ff0d02392482692b326463ac46f68bff1f4e1adc6638c5b18b23aa43f883fd22923e1c1d88451215e34ac72981231c324b8a77dd0ff0d023d5478154318d6e4134a1892b318b6316472490ff0d024c8c77d8eb11bf228d4a0187830fe20ff479b91491f0e463c4a784a707624c1c9f090af1a56342c9865431a56650c41468dfb18b6316435b92d10fe20ff479b9149129e3e1c87f86811eaa3b6c72493231d620ec42288d37215e53b47d18d2b22ae3e0c72981231f162ffc5e891251b8648aaa18d431256553b6a768f5718562ffc4289191026a50dc42b813720bd50c662c8c5b1bf63e74a1887f122923cdc4a783fd1f0e1adc72490ff0d023b7c51a85951a6e4c8c7584edf9c923b7a69bc3b1215e286c9f04edfa1fe1a047aa8edb1f3a3b7c69b4fa3908a23248a854318d6e331ca0194311f4650da949d0ff0d023d54781505d9d06417296ace4921fe413434092b325aa27147aa8f9d26fa3b6c3f8940325254b56724904d21fe4acc9918cc718b6316434092d50fe2452466392d507fa3e1c3f88dfb1d620ec422894a51836453a949d2931a6f34dc7404dc1a09a43fc6e0930920fa3ea47618d9519a243fc82693091f52384c8ae8e3f138a299c10c94371a7e3e0c6068c2b10ae417c625912ea2bb43fc3408e131eaa3b6c82693091f52457491e939f1e6e1fbc6178fff1c3243fc3408f551db641349848fa924fa503c947938699a334f46688e3f20524e146804cd1a1fe1a047aa8edb1f4e34f483e8cd129c6455c70587f107fa3e1c76c8bff22ba48f46fc8e19272a34247588e2102460adc76b8e53228e0b9c7254e0ba0fa4e7c8ae923c9b2b3b0c87f904d1b824c247d4907d1b2a34f47058a6704324df43f88e1920a234fa705d0ff0d02382c7588e1917c5365676190ff209a37049848fa920fa1a046ca90ff26123ea483e937b1db64e249bb537ba0fa4dec5338f0ca6f747fc83e8cd121fe1a049bd90ff0d0241f499f8dfb23fe334473f87870c2a148490993a107fa38646428c871f0e2f8c7828eb0a67f50dc99f8f79247a4e7c79b87ef185e313c7ff533fa0fa43fc3408be31c163ac29bdd15726f60d843268ec1273e4cfc91e8f7917c54cfe96a933f296a3cca6cacf551db6365481491571c3230a26cad0ff0d023d5476d91ff19a241349848fa91b2a2f8c6148eb122ae4cfc747937aa9c7303470c8d092796538c62a9465252144be10a92c89c27384c5338f0c9c27384c76d90ff0d023d52709ce1321fe41349848fa9288e44bc7bc923d273e1fc499d9492a25f44bc87f868117c63ac499f8f370fde3a1c5ff91cb1d1a503c0968bb319f53a1e91e8c2f1ffe49f4a0789cb1d0d) (ReplayFast.packedGroup 6 0x43fc8204f3b991a3cec7f8868126be43725d4cbcf25662ea49ec943717fe3c7ca2f90ff0d023d5476d8f0328063c9c74092791e6e1fbc3f892b313962ffc9a8831d1c9234249be8c2f21b23ffa793ce191e4d4f665e7945f175243fc3408f551db63c0ca018f37129e1fbc9ec92b321fe1a046fc8eb11c322f8a9ecce8124f24acc4e5818117fe43fc340939526a20c747588e491a121e0c9ec4e939d2634f26fccdc128063cdc4a78df9030237343c1909f179235ba5d4cbcf23fe517c87f86811eaa3b6c7818ba91bfe370495994031d820d846ea8cc70fe20ff435b8a352732370495989cb28063cdc4a786b7146a37e45ff8dcd21fe1a047738eb522ad4e669cc8daf1a2a49043d891852566392474990cd26fa34f28c2ce19270d4e666ff8dc12566272c5ff90ff0d02455c9ca9351063a49047588e491a1217141df8783273246125d4d2791d024acca018f37129e1fc47608a3517fe43fc340935f175242e49598bcf175243fc3408f551db652b493c84e523fe3eac7c68a031ffe35fc0fd9102a17338645f190b91d6229843c18e171a113bd677a92b29b5f4acc70c8ef5270d3ad675a8daf1b4634f48708eb09d6b4acc70c9222a2af4acc8ab88cf26a13b9e6638ee70c3a3ad47608c1b21ed517e87f868128be3d5476d545f979e4acc87f868126be517c8aa92a3295a3a02a2fd2b3179e517c7ac52b3a566327c6e08fdb0eae2f3c87f868126be3d5476d901922aa31349514fdb81a6370264fcdc1193e3f6c84d8757191647fc87f8681193e4a0c9578c34a137034c6e04c9f993e41f484d8dc11be63fe43f88cc7239a4d046e48d02a39b32346478dc1198e37cc7fc87f1239a2fc499592812492353490b8dc99b823fe457480d30eae372284dcdc1213648da64fd2b3179e327c8a78f1f199243fc3408f5499933b6c6648dc11e3e34743f8914117760ff42ce8bb10d6e034c87a90ff0d024d7c9e581b91862462c7ab90a51cc6437c31493451d023954314831719ba02540848d7720fe455c53192c89cab1d5c8aa50df979e49e486f8e80a797370468e87f10b3a2ec406990f51be643fc340935f2796395497b90d31a7e34449398f570c5235dc9a28d96a5ef37045e78e5501a649e474092a3081e4bda664d437204a33246008e512546316ca014cc99b82034c6f98cc921fe1a049af8e812622455462d91baa29f370464f80d321ea43fc3408757229e50dc62c93f31b82327c8a7943721ea300c61381371cd14fce73193f321fe1a049af8fbd22aa3a045d48e1919c54fce9f98f551db531666e08c9f229e50dc3ab80d321ea43fc34093cb18b243fc340935f1f7a45547408ba91c32338a62cd3f31eaa3b6a62dcf3718b63164327875721d5462e645918b1cee0abc2f493fb2666535c3da94d09aef43fc3408d77012a04247d290311cf23d12818c5ef20623ac272ac7571b81398e69e8e551cc54fce5e793f325454f2e69e8f0ca29f37048ff90f521fe1a048a793cb1a7a3d546e08edb1a3a06e470c859d069e3b042728f771c6e1d5c06990ff0d024d7c9b28bcf1c4a3a7495153659d024d948aa8d771b6a3ed29e5d14f23fe43fc34093cb1eaa3b6a9e5cdc1179e4f2c6e08c310b3a3324773915703720d3c68e8ec109ca3ddc79b83e307fa39dc3ab86b721ea38bc399926ca79716746648ee722ae43d49e581b9069e347476084e51eee38dc1fe8e770eae034c87f868126be3284740927922aa042483f8e3b062e3d5c2dc82af0bd2430a936d26d1eae0c3415785e926664fec86187b521a932865e78ba91c4a4a8c3d593449c4b2ea497b8fab1c4a49b264fd0ff0d023d547815249991a37046ff8df31baa0adc9248c9f194243cc8788cf721ed4a066e08ff90fe22ba435d8d4d2502034c3ab8dc8a6cb2f3c6e08edb24f2034c740514f9b8234743f891ff229e1c0465193649917322c6e04bcf979e3702646cc8d1b8137fe6ff8dc0991f323c6e0cdc11af636cc1a8923e9dcf187452b92151dcd35ee6e08d7b0a4647c46bd4e93804606cc9644caf851a32bc7498f931d0552aea55940f17a62eac9ce51f197fe37046d78e19245935ee83e92b31af647c46dc8dc11aca50dc6f98ccf19b6375472394dd0296434c9ba93411f721fc26bdd1ff1af63e84a278e491b8236f47fb90050afe1e1c87f86811be6052c76e8c7f199e37046de8c1b1b6a0254855906f1c7e391490987f107fa39f47c38013253640cc9328a57064a3ac48ca88770a923a7a802c2d724793fdea1b88f70e3a42ac6da82d72479513e7d0944f21fe1a047aa8edb1fee35ec7d091ff1be6333c66d8dd51836370472390051f42513c6e089e3184e4032802d0050c9e2cac8808d151d8a1fc479b8ec1228d4016a278dc1200a48f27fbcff7286d3ee67dc8c8320d14dd669f93751e1947c66dc8dc11aca50dc6f98ccf1836391c8f88dc11b7a278c9b151f1a3e2316462d8d1d0fe20ff48a4914f094e329c8cd51f1a89e300452a91f1247a440467d818f012e3b0487e4db99b72530c16b923d1b823594a1b903118ba370487f86811eaa3ac476d940f0bde35dc7d250d39c8e278c8694e639cc6455a67dcb2b1d8a340c69f54c3a1fe1a045d88db9289e30047aa8edb1c3229549a294c3281e23bc6088cfa9b73333c6e08db91f1e3cdc71f9462a2032cac32791011be6))) (q (q (ReplayFast.packedGroup 3 0x36b69518dad204a53148198e1909e63bd49164d9fa566367c6fd8e9317bd4a1e78f8dc1179e4acc87f86811eaa3b6c14686b711be332c63e928725662ffc87f86811eaa272c8ab9395063a406c9a88eb11a124eec7248f371e194a1e9519025298a40cc27992869e6f3cdc3f783fd1f0e08648da8e29232d2ea65d4907d191e2f3c95990ff0d0232346a28f131e763d54a1f8edb1b5a52aa646cc8d191e37045e78cc71ff219343f890e51a8a3ceca1b8c970372009c6795437a86e302c64792b31a8a3cec5d68ff117b9302e8ff940f2566302c663851713964e1c6848e491dea086468a9166a81f43fc820940e9fe3) (ReplayFast.packedGroup 2 0x43fc34088df1eaa3b6c78f91ff195e3bd470c9349270e4a8a781cf551e054a1e9599287247a472c5e7940ea50f0d8c6e04f1f9e3e37045e792b3250e43fc3408f551db60a3435b88df199631f45ff8dad1b824acc5ff90ff0d02272c6cf8e850fe238646518d0917c64b8c9be8eb11c923bd48078f371a21)) (q (ReplayFast.packedGroup 1 0x3d5476d8e1927ee2f9c9118f15017253948854c05975230149594dab975236ac9594ba997524a1c5d490ff0d023c0c6e0836317513c0e78192b3179e) (ReplayFast.packedGroup 0 0x30146d58c8b1b824acc5d490ff0d02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000000000040080060000000000040462000000040400800400000120 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000000000040080060000000000040462000000040400800400000120 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
    exact eq.mpr (j14.mpr trivial)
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
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ _s 22 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j8.mpr trivial)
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
  have b48 : plus l z d 48 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ _s 47 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j16.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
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
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  exact peel_all [5,8,34,47,58,66,97,101,102,106,114,161,162,175,186,234,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b23,b29,b33,b48,b50,b51,b53,b57,b80,b81,b87,b93,b117,b121]) rfl
