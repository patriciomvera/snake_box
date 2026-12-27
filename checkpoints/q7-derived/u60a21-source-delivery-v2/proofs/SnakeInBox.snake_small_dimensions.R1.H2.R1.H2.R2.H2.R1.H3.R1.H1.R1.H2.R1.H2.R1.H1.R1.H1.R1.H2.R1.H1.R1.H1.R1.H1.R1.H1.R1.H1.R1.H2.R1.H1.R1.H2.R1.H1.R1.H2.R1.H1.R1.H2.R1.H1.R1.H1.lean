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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 141304358985967)) (leaf 35738356211759)) (.fork (.fork (leaf 44964896879) (leaf 139104664461493)) (leaf 53582199))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 62129856716879)) (leaf 58006419)) (.fork (.fork (leaf 68727060930605) (leaf 47832447000599)) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 136905775440055)) (leaf 135805189939383)) (.fork (.fork (leaf 70927023349823) (leaf 4506057)) (leaf 55827081))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 140202833862863)) (leaf 105015105904687)) (.fork (leaf 100617059360903) (leaf 4456897))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 132506252353681)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 4374801) (leaf 62125695688749)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 40266702889)) (leaf 130304007577645)) (.fork (leaf 29138736029701) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4309289)) (leaf 132505178546321)) (.fork (.fork (leaf 464852542219) (leaf 1129071441495734758279226654792)) (leaf 5021748))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 1178586625400023222798062420060)) (leaf 4555235)) (.fork (leaf 935920755438411884356153589818) (leaf 4243757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 139104933028021)) (leaf 68727329169461)) (.fork (.fork (leaf 140202833862871) (leaf 72018481422339)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 4538837) (leaf 55531042054213)) (leaf 4530727)) (.fork (leaf 1005271995260933923337441165334) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 66524816023605)) (leaf 29140078370853)) (.fork (.fork (leaf 4571529) (leaf 1158785629363652716749034913876)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 4538849)) (leaf 4596271)) (.fork (leaf 861672762837928402911926845516) (leaf 97318524526737))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 911196409186092210184164016176)) (leaf 35736342732817)) (.fork (.fork (leaf 453979579121) (leaf 118211393151111)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 4374829) (leaf 1143928535577249675704961974350)) (leaf 141304224555201)) (.fork (leaf 437334549187) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 136904298930391)) (leaf 35736342749201)) (.fork (.fork (leaf 70926889607261) (leaf 458677773053)) (leaf 140204310323415))) (.fork (.fork (.fork (leaf 4506083) (leaf 4538831)) (leaf 136901614280857)) (.fork (leaf 4276533) (leaf 57252663))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473271)) (leaf 131407143526567)) (.fork (.fork (leaf 4440533) (leaf 4407755)) (leaf 4358451))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 708149458509379421723259224078)) (leaf 43432789811215)) (.fork (.fork (leaf 4235779) (leaf 4555257)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 66527500738633)) (leaf 54494462076)) (.fork (.fork (leaf 4334095) (leaf 54843921)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 1267728283084220674327277469824)) (leaf 653)) (.fork (leaf 655) (leaf 4522489))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 124808731320451)) (leaf 4210967)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 443777786579)) (leaf 57269049))) (.fork (.fork (.fork (leaf 4563499) (leaf 4522495)) (leaf 87421443301511)) (.fork (leaf 1158785629363652716749034520660) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4391293)) (leaf 124808194449539)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 732911281978543932467369508872)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4292891)) (leaf 911196409186092209084383756336)) (.fork (leaf 4555201) (leaf 69825364353055))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 17044242358287)) (leaf 51129237069845)) (.fork (.fork (leaf 123709622493337) (leaf 69825364418639)) (leaf 4407803))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 95110776004621)) (leaf 120407194820635)) (.fork (leaf 132503030833297) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 4407683)) (leaf 4497955)) (.fork (.fork (leaf 575) (leaf 4292941)) (leaf 4538835))) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (leaf 4292989)) (leaf 55056939)) (.fork (leaf 56908557) (leaf 463107498759))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 85218258280459)) (leaf 4538839)) (.fork (.fork (leaf 469013799703) (leaf 4440525)) (leaf 1242968575382764907674482425974))) (.fork (.fork (.fork (leaf 435992208065) (leaf 127007486189767)) (leaf 985462536780692576485103419406)) (.fork (leaf 4260169) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 48934106603545)) (leaf 56171187)) (.fork (.fork (leaf 53008689) (leaf 4243805)) (leaf 4506087))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 1124114240803434059977488121926)) (leaf 139105067180253)) (.fork (leaf 4432411) (leaf 123709890896033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 54628696190)) (leaf 65426780905495)) (.fork (.fork (leaf 4588021) (leaf 99509359386645)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 861672761804897222335639683100)) (leaf 127008023060679)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 4407779)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4465183)) (leaf 141304358985975)) (.fork (.fork (leaf 4489679) (leaf 29139004465157)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 4489713)) (leaf 85214231765019)) (.fork (leaf 70926621089897) (leaf 4424081))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 226)) (leaf 831958574674898568059919368208)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 812149115899509319876720754696)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 911196409186092210183895384112)) (leaf 4358525)) (.fork (leaf 4309329) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 95118829920301)) (leaf 98)) (.fork (.fork (leaf 48051224604) (leaf 56515293)) (leaf 53002939))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 851768033450251791294591041560)) (leaf 4358453)) (.fork (leaf 130) (leaf 51272843340))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 51132995575837)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 88521357598865) (leaf 48934106112023)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 1049828770395719859609753681960)) (leaf 136904298930377)) (.fork (leaf 439213826761) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 123708011454623)) (leaf 57645927)) (.fork (.fork (leaf 136905641205941) (leaf 633)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 58384671)) (leaf 56892171)) (.fork (leaf 83022322917507) (leaf 51129237069837))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 48933972287513)) (leaf 122606352326811)) (.fork (.fork (leaf 92918464454791) (leaf 643)) (leaf 5218911))) (.fork (.fork (.fork (leaf 55450203) (leaf 57990033)) (leaf 461765157637)) (.fork (leaf 4506031) (leaf 4260175)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 123709085573325)) (leaf 105015105675311)) (.fork (.fork (leaf 99516339658901) (leaf 53975463)) (leaf 4235779))) (.fork (.fork (.fork (leaf 40132468775) (leaf 105015105904783)) (leaf 4456865)) (.fork (leaf 51132727140365) (leaf 950815326183454880137596502112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(monoC true 29 8 (by decide))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 29140078338053)) (leaf 35737953558581)) (.fork (.fork (leaf 118208171532423) (leaf 46734412161093)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 4522401) (leaf 88521223397525)) (leaf 140202833862815)) (.fork (leaf 127007083520135) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 455858856691)) (leaf 4456887)) (.fork (.fork (leaf 132506789404841) (leaf 58384705)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4211019)) (leaf 1030033819615609697566438064160)) (.fork (leaf 4211023) (leaf 64328208916533))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 452637237995)) (leaf 4522421)) (.fork (.fork (leaf 4276503) (leaf 4211031)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 4358521) (leaf 56154801)) (leaf 110512261111943)) (.fork (leaf 128108608643271) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4440541)) (leaf 40669405231)) (.fork (.fork (leaf 4276565) (leaf 7129)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 4571585) (leaf 673482905652448238364382052364)) (leaf 1163737994057491022557568221270)) (.fork (leaf 4506001) (leaf 84122371432583))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 141300197744801)) (leaf 132507057627309)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 130306155323589)) (leaf 4522389))) (.fork (.fork (.fork (leaf 4506097) (leaf 124807791796355)) (leaf 4276521)) (.fork (leaf 4432411) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 29139004497941)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 34636696870935) (leaf 141303419248833)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 454113813233)) (leaf 841863303177095435342177665044)) (.fork (leaf 46734143692805) (leaf 132506252353743))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 34638307647519)) (leaf 5014110)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 4588033)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 118209782145159)) (leaf 4407799)) (.fork (leaf 132505178595533) (leaf 4587979)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 101717107974297)) (leaf 443509318355)) (.fork (.fork (leaf 66526426865689) (leaf 109410601984131)) (leaf 4424073))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 4571575)) (leaf 1084509830362490931463398277174)) (.fork (leaf 136905372803273) (leaf 62127843418185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4260121)) (leaf 473846227747)) (.fork (.fork (leaf 4489613) (leaf 4571571)) (leaf 4456945))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 1030033819615609698665949691936)) (leaf 4587989)) (.fork (.fork (leaf 45636067449) (leaf 4276581)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 475188568873)) (leaf 58186665)) (.fork (.fork (leaf 113811198697607) (leaf 120406926254107)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 56367819) (leaf 438945358537)) (leaf 140204578889919)) (.fork (leaf 96218744217647) (leaf 55530236715013))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 1247918824308831417896466317432)) (leaf 54532587)) (.fork (.fork (leaf 4489697) (leaf 86322064891931)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 109411541508227)) (leaf 96210556149799)) (.fork (leaf 4358441) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 137997233135739)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 141300197695649) (leaf 132507057823917)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 450892194535) (leaf 822053844696854088489839919116)) (leaf 452368769771)) (.fork (leaf 4424105) (leaf 4260119))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 472235418401)) (leaf 57449295)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 97318389293101)) (leaf 54680061))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 51133264076869)) (leaf 106114751766673)) (.fork (leaf 31339638497305) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 61029271330887)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 55528894341157) (leaf 135805726941411)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 43756789853) (leaf 123709085556937)) (leaf 131407143362735)) (.fork (leaf 101716972740661) (leaf 4276531))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4342021)) (leaf 4309361)) (.fork (.fork (leaf 4571573) (leaf 4260167)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 4325757) (leaf 140204444672215)) (leaf 4358529)) (.fork (leaf 68727597867061) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4522393)) (leaf 57088803)) (.fork (.fork (leaf 50601672770) (leaf 33538661785629)) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 58219437)) (leaf 1143928535577245169356555534414)) (.fork (leaf 4342047) (leaf 26941055115281))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 55] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 1183547452611514839356069363806)) (leaf 455456154355)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 56875785)) (leaf 4227357))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 51132727140421)) (leaf 639)) (.fork (leaf 96214716899371) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 48934106505287)) (leaf 4407703)) (.fork (.fork (leaf 96214716899367) (leaf 137997098901595)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 476933612333) (leaf 107212249784323)) (leaf 53942691)) (.fork (leaf 112711552868493) (leaf 58384765))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 128108474425541)) (leaf 55401045)) (.fork (.fork (leaf 134704738771141) (leaf 58039191)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 4260137) (leaf 57730333745221)) (leaf 629)) (.fork (leaf 4424133) (leaf 131403384971311)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 42280214599)) (leaf 98416693764227)) (.fork (.fork (leaf 58384725) (leaf 931005867666333557036501762104)) (leaf 4456919))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4424089)) (leaf 96218475782191)) (.fork (leaf 55530505150469) (leaf 767577834835439091427274178582))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 140203907735759)) (leaf 69826572574767)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 121510330736797)) (leaf 4268551))) (.fork (.fork (.fork (leaf 53598585) (leaf 4358523)) (leaf 46843117578)) (.fork (leaf 99509359501333) (leaf 136903762043081)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4424137)) (leaf 4587977)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 57432909)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 4440523) (leaf 114912724066501)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4227429) (leaf 4456929))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 460154348287)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 62125695672361) (leaf 123705863938201)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 57285435) (leaf 53286355050)) (leaf 114912858317001)) (.fork (leaf 105015642808479) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 85214097530899)) (leaf 123710025179297)) (.fork (.fork (leaf 57105189) (leaf 4227381)) (leaf 43085619283))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 457335431929)) (leaf 135805190037671)) (.fork (leaf 85214231748619) (leaf 54319569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 4456855)) (leaf 4424149)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 4563499)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 460020114175) (leaf 762606125262424593148619816980)) (leaf 44535523123271)) (.fork (.fork (leaf 136905775308983) (leaf 140204577906811)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 693292364427837482149534138376)) (leaf 127008023044231)) (.fork (.fork (leaf 100617059377319) (leaf 4374849)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 4587983) (leaf 97318390276241)) (leaf 55958169)) (.fork (leaf 458543538941) (leaf 95110776053773))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4473299)) (leaf 4227373)) (.fork (.fork (leaf 58384665) (leaf 4366867)) (leaf 4391281))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4243717)) (leaf 51944013910)) (.fork (leaf 130303739076653) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 96211495690287)) (leaf 4440531)) (.fork (.fork (leaf 137997233119323) (leaf 4407695)) (leaf 4227441))) (.fork (.fork (.fork (leaf 122) (leaf 62126769446957)) (leaf 91819355463811)) (.fork (leaf 140204713140347) (leaf 55417431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 31, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 99513654517813)) (leaf 123709622493385)) (.fork (.fork (leaf 67626206978075) (leaf 117110136348821)) (leaf 831958574674898568059919368264))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 26)) (leaf 4325661)) (.fork (leaf 88521223381137) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4489729)) (leaf 68725718556749)) (.fork (.fork (leaf 57662313) (leaf 437468783299)) (leaf 4325717))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4440571)) (leaf 1109271653573455062324326301760)) (.fork (leaf 59928820162629) (leaf 62129856700463))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 26941189365801)) (leaf 141304358772929)) (.fork (.fork (leaf 4358513) (leaf 4456841)) (leaf 54335955))) (.fork (.fork (.fork (leaf 42145980485) (leaf 1257824460501553204927940493436)) (leaf 140200686117039)) (.fork (leaf 76425118900227) (leaf 1030033819615609698666218192928)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 127004935774343)) (leaf 4588031)) (.fork (.fork (leaf 139103322218653) (leaf 473711993635)) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 96211495673871)) (leaf 74225826193411)) (.fork (leaf 105015105871919) (leaf 56335047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 66528440148023)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 42682916941) (leaf 1247920940039705221737177874552)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 4424189) (leaf 47830836387863)) (leaf 439079592649)) (.fork (leaf 53823291506) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1084492905179650891422031331382)) (leaf 4505993)) (.fork (.fork (leaf 4522423) (leaf 141304224768237)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 14844950634499)) (leaf 861672762837928402911926845468)) (.fork (leaf 473577759523) (leaf 1228113899115955198964373520496))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 123709890863261)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 51407077454) (leaf 135804250415303)) (leaf 4243739))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 35738356146207)) (leaf 469282267927)) (.fork (leaf 631) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 53385567)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 95115071037453) (leaf 85218258296859)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 49796268086) (leaf 123709622460577)) (leaf 132506789159081)) (.fork (leaf 4325725) (leaf 4334095))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(monoC true 4 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 47782756376)) (leaf 56531679)) (.fork (.fork (leaf 120407060602907) (leaf 88521357615247)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4588003)) (leaf 4260177)) (.fork (leaf 120406926319643) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 127008962797667)) (leaf 46732801122309)) (.fork (.fork (leaf 140203907735727) (leaf 119311441666201)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 625)) (leaf 1153833264669796396540917596242)) (.fork (leaf 55073325) (leaf 58384657))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 1143923699357457876775989264462)) (leaf 54303183)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 4465183)) (leaf 4325657))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 1084509830141125496230477217846)) (leaf 58383297)) (.fork (leaf 62127843385361) (leaf 121506840682651)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 95118293082253)) (leaf 136905775440087)) (.fork (.fork (leaf 35737416622125) (leaf 112705378295877)) (leaf 4424141))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 85221748859011)) (leaf 123710025162911)) (.fork (leaf 101716973658265) (leaf 125906229502117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(endC h 7 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 96210421866511)) (leaf 141302345244833)) (.fork (.fork (leaf 35738356211743) (leaf 123708011454617)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 4276485) (leaf 1238016210762704572061983604852)) (leaf 4440573)) (.fork (.fork (leaf 56187573) (leaf 4489665)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4571553)) (leaf 99517413531813)) (.fork (.fork (leaf 141302345474209) (leaf 140203907735783)) (leaf 4555191))) (.fork (.fork (.fork (leaf 4456857) (leaf 970595771292620742025836265480)) (leaf 66526426882133)) (.fork (leaf 58399683) (leaf 4243813))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4211027)) (leaf 4424161)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4473303)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 139103322218709)) (leaf 4522491)) (.fork (leaf 4325697) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 132506252353741)) (leaf 48934106603603)) (.fork (.fork (leaf 99515801968661) (leaf 4309321)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 92919001325703)) (leaf 4571537)) (.fork (leaf 4497955) (leaf 121510599237781))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 123708011454621)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 53565813) (leaf 4342101)) (leaf 4522465))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 451026428647)) (leaf 123705863954577)) (.fork (leaf 641) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 1138976170883411369896697168012)) (leaf 4506061)) (.fork (.fork (leaf 53795217) (leaf 70927023824991)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4227369)) (leaf 52231030431771)) (.fork (leaf 583) (leaf 1267728283084220669928156954752))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 112706183602245)) (leaf 114912724033613)) (.fork (.fork (leaf 42334217707533) (leaf 66528037642313)) (leaf 56351433))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 62127843434573)) (leaf 123709622509769)) (.fork (leaf 121509793800269) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4374811)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 117111747322053) (leaf 106115288703129)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4538769) (leaf 127005338443943)) (leaf 671)) (.fork (leaf 138003407855771) (leaf 141304224751857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 43354087511)) (leaf 100615985488007)) (.fork (.fork (leaf 53017886822) (leaf 4522395)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4506059)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 4489725) (leaf 4473257)) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 53689057392)) (leaf 136905372803303)) (.fork (.fork (leaf 141304358985951) (leaf 132506252353737)) (leaf 4522419))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 119311307448473)) (leaf 111610833232003)) (.fork (leaf 4522463) (leaf 4456873))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 50467438656)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 4292909) (leaf 140204310323383)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 54696447) (leaf 1163730740281207899548793618518)) (leaf 454248047345)) (.fork (leaf 70927023825015) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 135805324288227)) (leaf 134705812644067)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 123709085573321)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 128107668906181)) (leaf 4227333)) (.fork (leaf 4358501) (leaf 41743278143))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 1134023806189564056888371396682)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 107211712913411) (leaf 5021876)) (leaf 4309293))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 119311441764563)) (leaf 45631544647683)) (.fork (leaf 4522497) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 4342045)) (leaf 52229017165851)) (.fork (.fork (leaf 99509896388629) (leaf 1228113899115955198962762645616)) (leaf 68727732084845))) (.fork (.fork (.fork (leaf 4571523) (leaf 4342039)) (leaf 4456953)) (.fork (leaf 4424129) (leaf 4342033))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 62129722662957)) (leaf 68726792233005)) (.fork (.fork (leaf 141304224751841) (leaf 69827109511223)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 66528037642341)) (leaf 445254361817)) (.fork (leaf 4538777) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 70927023743041)) (leaf 45501833335)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 585)) (leaf 55777923))) (.fork (.fork (.fork (leaf 57056031) (leaf 136904835915945)) (leaf 4473301)) (.fork (leaf 1163737994057491022556762914902) (leaf 113810124955783))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 132506789404873)) (leaf 139105067245805)) (.fork (.fork (leaf 4424097) (leaf 141303956119769)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 39058595863)) (leaf 62129454227497)) (.fork (.fork (leaf 44535523123217) (leaf 4456849)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 96210421899279)) (leaf 4227353)) (.fork (.fork (leaf 44535388905489) (leaf 47380054034)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 54352341) (leaf 123705863954585)) (leaf 136905372803301)) (.fork (leaf 132506789388457) (leaf 451160662759))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4243797)) (leaf 72019286728707)) (.fork (.fork (leaf 4276601) (leaf 106115557138605)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 4243787) (leaf 57072417)) (leaf 121510330736837)) (.fork (leaf 58384693) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 4555259)) (leaf 95111849811981)) (.fork (.fork (leaf 127008828317795) (leaf 4260113)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 58384741) (leaf 141304224686305)) (leaf 123709890928845)) (.fork (leaf 4555177) (leaf 4440469))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 38521659407)) (leaf 4243763)) (.fork (.fork (leaf 132503030849709) (leaf 125908377215173)) (leaf 4301323))) (.fork (.fork (.fork (leaf 455724622579) (leaf 58384753)) (leaf 955748349207967563039883952259)) (.fork (leaf 4588017) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 132504104607917)) (leaf 4407731)) (.fork (.fork (leaf 106113677861009) (leaf 110512261243017)) (leaf 172))) (.fork (.fork (.fork (leaf 53926305) (leaf 103915728511021)) (leaf 30238650343447)) (.fork (leaf 4210975) (leaf 1129071441200555326253214793800))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 141304358969585)) (leaf 66526426767385)) (.fork (.fork (leaf 53205321) (leaf 66524279119897)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4489645)) (leaf 673482905652376172523805573128)) (.fork (leaf 141303956250817) (leaf 4440565)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4456951)) (leaf 66526426865737)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 1030033818471898054197563752480)) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 4325685) (leaf 140204578889967)) (leaf 473980461859)) (.fork (leaf 37934560485379) (leaf 120406925860891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 4538829)) (leaf 123710025162959)) (.fork (.fork (leaf 55614063) (leaf 55040553)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 4506029) (leaf 466060649233)) (leaf 114912455172233)) (.fork (leaf 66527500738601) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 43433863553039)) (leaf 645)) (.fork (.fork (leaf 457201197817) (leaf 130304812884013)) (leaf 4538755))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 87421577420827)) (leaf 103915996995637)) (.fork (leaf 1030033819615609698666218127392) (leaf 4391245))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 134702322327605)) (leaf 615)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 4555261)) (leaf 4260225))) (.fork (.fork (.fork (leaf 58384681) (leaf 45099130993)) (leaf 822024830477183337389646970892)) (.fork (leaf 95117218521101) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 92919001391241)) (leaf 139103322218701)) (.fork (.fork (leaf 140204578660475) (leaf 1262776220732490710621275799678)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4391269) (leaf 140200686117047)) (leaf 85218258313243)) (.fork (leaf 101716973494325) (leaf 53188935))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 59930430972003)) (leaf 86322065793051)) (.fork (.fork (leaf 130307497500845) (leaf 4260209)) (leaf 55433817))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 50064736314)) (leaf 114912724066449)) (.fork (leaf 4456905) (leaf 4276553)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 4292929)) (leaf 464718308107)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 99517815234611)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 4538779) (leaf 42334217674757)) (leaf 95115071070253)) (.fork (leaf 123709085196433) (leaf 4260217))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 96216999387271)) (leaf 96217938911367)) (.fork (.fork (leaf 461496689413) (leaf 99509896421429)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 55630449)) (leaf 127005875314855)) (.fork (leaf 931005867408065628105368862776) (leaf 44535388872717)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 43891023967)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 141304358969569) (leaf 4292895)) (leaf 53746059))) (.fork (.fork (.fork (leaf 57729796874309) (leaf 649)) (leaf 31339772813337)) (.fork (leaf 458812007165) (leaf 1242968575345848894931856703606))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 66527500509225)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 44535523156041) (leaf 577)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 99517816152117)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 443643552467) (leaf 55531042086981)) (leaf 18144022454295)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 4571565)) (leaf 4301323)) (.fork (.fork (leaf 444985893593) (leaf 464584073995)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 1138976170440675999679115264076)) (leaf 96214716899343)) (.fork (leaf 85214097530891) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 58384719)) (leaf 114912858284177)) (.fork (.fork (leaf 54663675) (leaf 68726792429613)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 4292893) (leaf 35736342749209)) (leaf 1158785629363639204299945443412)) (.fork (leaf 123709085556881) (leaf 70922862583841)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4292945)) (leaf 58384717)) (.fork (.fork (leaf 64328477483107) (leaf 87421711769627)) (leaf 4473223))) (.fork (.fork (.fork (leaf 4424185) (leaf 469148033815)) (leaf 599)) (.fork (leaf 58384761) (leaf 1119166712108022117865006071876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4440499)) (leaf 106114751783085)) (.fork (.fork (leaf 4424177) (leaf 68727732084829)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 4473337)) (leaf 4456961)) (.fork (leaf 128106594902153) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4555249)) (leaf 123705863938193)) (.fork (.fork (leaf 4587981) (leaf 118207768879239)) (leaf 55024167))) (.fork (.fork (.fork (leaf 4407775) (leaf 141303956299993)) (leaf 4571547)) (.fork (leaf 4522457) (leaf 136904298930389))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 131404458745903)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 623) (leaf 4555239)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4489633)) (leaf 4342043)) (.fork (leaf 1228113899115946189564484649072) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 673482904471784551806394269704)) (leaf 4309253)) (.fork (.fork (leaf 134706081079523) (leaf 980510172086854270676569718796)) (leaf 4522493))) (.fork (.fork (.fork (leaf 4342109) (leaf 4366867)) (leaf 140204444672231)) (.fork (leaf 70926084153425) (leaf 4587991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 440556167885)) (leaf 635)) (.fork (.fork (leaf 135805190037703) (leaf 64328745918563)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 140203773255855)) (leaf 35737953542169)) (.fork (leaf 693292364427837485998026178580) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 1005271996146404661023355322390)) (leaf 457066963705)) (.fork (.fork (leaf 4276505) (leaf 836910939368709853920291733522)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 4243741)) (leaf 134705544077493)) (.fork (leaf 53959077) (leaf 1138976170883411369896294056012))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 116008879808643)) (leaf 24740152582149)) (.fork (.fork (leaf 4243837) (leaf 4268551)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 136904835670185)) (leaf 4210999)) (.fork (leaf 52212482138) (leaf 135804653068439)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4260151)) (leaf 55253571)) (.fork (.fork (leaf 44) (leaf 127005338427527)) (leaf 950815326183454877938036244544))) (.fork (.fork (.fork (leaf 4292987) (leaf 461630923525)) (leaf 4489727)) (.fork (leaf 4473315) (leaf 1178595087880760525202285363292))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4407707)) (leaf 4391241)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 35736342732825)) (leaf 4325655))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 688339999733990172990103502854)) (leaf 4260161)) (.fork (leaf 136904298930329) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 56695539)) (leaf 132507192058031)) (.fork (.fork (leaf 4530727) (leaf 4276569)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 4538773)) (leaf 250)) (.fork (leaf 48856629288) (leaf 732911281978507899821858521096))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 679)) (leaf 139100905971885)) (.fork (.fork (leaf 4210971) (leaf 57629541)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 4407727) (leaf 127008828350631)) (leaf 931005867666333555936184696888)) (.fork (leaf 35738356228129) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 55974555)) (leaf 87420906365063)) (.fork (.fork (leaf 4374789) (leaf 138003542139035)) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 44535522664463)) (leaf 455590388467)) (.fork (leaf 48933703852101) (leaf 4456911))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 4 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 55810695)) (leaf 807196751205662006868798095366)) (.fork (.fork (leaf 96210421899303) (leaf 34636696870927)) (leaf 1267728283084220674327277207680))) (.fork (.fork (.fork (leaf 673) (leaf 78624276406403)) (leaf 4407783)) (.fork (.fork (leaf 58022805) (leaf 841863304062557166928214392852)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 118210990497927)) (leaf 62129453998121)) (.fork (.fork (leaf 58203051) (leaf 125909316690019)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 67626072694811)) (leaf 101717107974313)) (.fork (leaf 136901614297269) (leaf 139105066262651))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 70926889607277)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 130303739125805) (leaf 46173003905)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 4227393) (leaf 131403384938543)) (leaf 131407277777123)) (.fork (leaf 4588027) (leaf 4522487)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 1158785629216065251710269030484)) (leaf 70926889607285)) (.fork (.fork (leaf 4243795) (leaf 54499815)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 4571561) (leaf 136903762043093)) (leaf 18144022437905)) (.fork (leaf 4243835) (leaf 24740957921293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4505987)) (leaf 80823433846787)) (.fork (.fork (leaf 4325683) (leaf 4440501)) (leaf 58384669))) (.fork (.fork (.fork (leaf 42817151055) (leaf 139105067032699)) (leaf 4292939)) (.fork (leaf 57613155) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 123709622395033)) (leaf 99509627953173)) (.fork (.fork (leaf 68725718556701) (leaf 66528305913909)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 4358445)) (leaf 42336097181701)) (.fork (leaf 88521223397517) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 136905775325399)) (leaf 35737416605737)) (.fork (.fork (leaf 105014032031895) (leaf 53762445)) (leaf 4506063))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 4522453)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 18143888236565) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 478275953455)) (leaf 57730333810761)) (.fork (.fork (leaf 4456839) (leaf 103916265447477)) (leaf 4211015))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 4342041)) (leaf 4440493)) (.fork (leaf 48934106505241) (leaf 5014111))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 827006209981051255601953849358)) (leaf 437603017411)) (.fork (.fork (leaf 31339772813353) (leaf 1049843277800703140339202981928)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 881482221023039860632889884708)) (leaf 1138976170883411369896697167948)) (.fork (leaf 4473319) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 42951385169)) (leaf 53778831)) (.fork (.fork (leaf 647) (leaf 34637770743847)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 46574649350)) (leaf 99513654485013)) (.fork (leaf 99517816021045) (leaf 470624609051))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4407687)) (leaf 4571527)) (.fork (.fork (leaf 47834058006599) (leaf 693292363247137775041065943048)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 4489723) (leaf 443375084243)) (leaf 851768033450251791294591041608)) (.fork (leaf 110511187435657) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 141303956250849)) (leaf 52822711)) (.fork (.fork (leaf 4522451) (leaf 136904835899561)) (leaf 681))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 445120127705)) (leaf 56138415)) (.fork (leaf 593) (leaf 822053845287203942044074016780))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 54893079)) (leaf 4309265)) (.fork (.fork (leaf 56548065) (leaf 141304358904033)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 85222151577731)) (leaf 58384685)) (.fork (leaf 464449839883) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 54712833)) (leaf 54876693)) (.fork (.fork (leaf 4440475) (leaf 51129505521691)) (leaf 4424117))) (.fork (.fork (.fork (leaf 48453926946) (leaf 767577834835439091427274276902)) (leaf 4596271)) (.fork (leaf 141303419248849) (leaf 95119232573485))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 62127843434569)) (leaf 4407759)) (.fork (.fork (leaf 106115691372719) (leaf 18144022454287)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 4325659) (leaf 66524279136309)) (leaf 4399639)) (.fork (leaf 4473335) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 441898509007)) (leaf 4538785)) (.fork (.fork (leaf 4407767) (leaf 56924943)) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 30239724216359)) (leaf 970605442699177659059233914888)) (.fork (leaf 665) (leaf 476665144109))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x330a684ccc51576330a683ccc5054a0b5a682ccc510320b5a5b5cb6b1989340e66282c31985340625e8cc499ff037c6624cfd9512331267dc70d198933e61a08cc499ef22e46624cf58e8a07d2679ca690dea03a2678c6f30b1a177c3f6827b12b2059c47b8993092e0202677c89905c932ee65d85eb063933ae6698cd10b2a23fc53780c70c022ab46604ced92ea1c2c2d48ce10c1212a46768cbb18de336c1ab84bb063a0ec42f584e5055a04f46754ced861e101418e4ceb8aba084a670c94b18de3382674c29f10263174630895299cf09c41094ce5929633864e3821299b732dc56c8bbd17760a3c0ca87531979338e6688b4316822cec6718b411676336c1648c0b181e33843524ce39516303460982c90d4a1d9c0634ce1967e1d9c1358cdf94de33763008aac99b733441cb80c7102e1d9c30086a5155a305466cc26b167d335e32886090952101418e4b3f962a2c5c4cf8535011a137a663ccd319a22ce42ca8a6f0c0223fc0638cc1155a09ac0468cc70a6a2cd460782c8998f1bec2ca8a6f0c02031c47f8cc69673334466988ff0b2a031c59c8b3f19ab0b2460586a499a71bec668c223199f2c6458b8ccf05e21f6c46e836104d62a2c0468bdf0a69333e26f8b15133e2f645ed853515161b241b087da999b0c3c20284a89997127c60b8c1115d200dc3448cc98d4a2cd41644cc78d4a330460a8aad0a6a09ac0464cc39466330a662c6c119871fbc23c4cc199822cd459e82c9181a2a2a660c6a51816304c1648b37151532fe2488bb9101132f62488c99101132ee52a8cb993ca32de56c8382996b16142db4cb3833216da658c9eb0b6d32be33c85b6995b0a4c2db4cab900216da654c4890b6d329e2f885b6994b102c2db4ca3953a16da650c7190b6d327e12885b6993b16dc16d81cc993716dc49781cc993316dc1e681cc992f18643554c9584761aaa649c4390d55324602f86aa991f2b143554c8d92ee2122645c5f51091322610b8848990f10444244c85808a2122641caa510913206390884898ff0d644244c7d91a6212263dc54f109131e635c884898ef0b9c4244c7590aa2122639c4d3109131c63c3884898df212416584c898db212454784c898d7212445e84c898d316dc0f680ee98cf16dc1f180ee98cb16dc00c80ee98c716dc57b80ee98c3212442883c898bf212426883c898bb212407b83c898b7212449c83c898b3292c3554c5786621aaa62ac8ab0d55314e29286aa98a304fc3554c4f931a1aaa626c60b0d55312e11586aa98931e843554c47884e1aaa622c0530d55310e20386aa98831aac01d82d6987f1aac54d82d6987b1aac1a682d698771aac46482d698731aac2a082d6986f1aac0ae82d6986b1aac4d582d698671aac12782d698631aac3df82d6985f09bc0774c2d88d203ba615c09101dd30a651e80ee984f1b3c0774c25803a03ba611c77d01dd30861d780ee983f24640774c1d897203ba60dc0ef150a24b260cc0ef067a24b260bc0ef0a6224b260ac0ef133624b2609c0ef0c3624b2608c0ef047a24b2607c0ef087624b2606c0ef00c224b2605c0ef158e24b2604c0ef10ae0f22603c0ef09aa0f22602c0ef01f20f22601c0ef127e0f22600c7650d552ffe1ca86aa97fb23f43554bfb8792164c0774bf9879206a40774bf7879227f40774bf587921a1c0774bf381fe0f225f8c94507912fbe2e683c897db07bc1e44beb95f20f225f4c77707912f9e1d483c897cb243c1e44be3879226540004be1879208cc0004bdf879210bc0004bdd8792016c0004bdb87921cdc0004bd987920db40004bd7807e07325eacaa303992f4e38e81cc97a30d4c0e64bcf80fa07325e6ca2703992f2e35981cc97930b840e64bc7909e07325e2c4cf03992f0e0e68b0d0b6d2f060e6878f0b6d2efe1e081cc977b073416685b69777073454a85b69773073446285b6976f11cc16b4bb581360b5a5d9ca4705ad2ec636d82d6975f0c0416b4bad90e60b5a5d5c1bd09912ea650b84c8974f1a8c2644ba5858e13225d1c83b09912e86264861f10912e7e0e6814112592e760e6898f12592e6e0e6860d12592e660e6822d12592e5e57282d6972b05f416b4b93939a0b5a5c8c65705ad2e3e13a82d6971b1f9416b4b8b88de0b5a5c4ca4105ad2e1e36982d6970b0bf416b4b8390da0b5a5c0c2d700f61aaa5bfc2d7144a1aaa5bec6af05ad2dee16b82dd0d552de616b84cb0d552dde16b80f10d552dd616b89310d552dce16b85bb0d552dc616b81d30d552dbe16b878d0d552db616b80e50d552dae25082d696d3168c4964b67941e24b25b2c69d12592d8e15c892c96c320c44964b5f896624b25aec0d712592d6e53f892c96b31c1c4964b578f5224b25aac43112592d4e55f892c96a31ce44964b4f86de24b25a6c92d0fd603ba5a5c92d013203ba5a4c92d148a03ba5a3c6d912592d16496887101dd2d0e496810901dd2d0649685db01dd2cfe49683f501dd2cf6496802901dd2cee4968add01dd2ce6496838701dd2cde49688f501dd2cd6496858901dd2cce496853300012cc6496814d00012cbe496899d00012cb616b835b0d552cae0b582d6965326ec16b4b278c7a0b5a592c26305ad2c8e3e782d69643115c16b4b1f87d6000258ec02100012c6e00085ed07912c66000844b07912c5e000807707912c560008a210791) (q (ReplayFast.packedGroup 6 0x38246f18de89d933b245604ed7800614843c84ed585ca3b4e2fb87cc9da30f0c2f94ecf8a42000a73bc75f0a5239da766c97100b93b2e2028e989d9312d47238a1e9d8f37443074ec587621fb45648c6306ae2a1c25d877f087a010c4eb85cb02cd3b0e64d8491063a25d433a879f1d83140475fcaed14ed3a1e21e8e869d7b1e7c4ba4ebb91ee125a75cc56910e93ade40488ef0ffd3ad606c8eb382a20f2a72fcdbb1cbd386670c8cd29d631364334821c9d5f0f0c3844ead8a0232f6242867511de32f2755cdb50f5d3aa61e18a429aa32fd46a84ddb9bb60c72753c82511253a9618387669d47059c0408569053613c43af4e619cc20c72750c56909e13a7e3af8e769c37334c7148ccf1c3620f274ec2b715013a6e3cf87e09d3312a43044e179c2e286a74bcd8712d9386e7078e1b076d383e6ad8e0e9cab32ec3488e549d2b254c2218e9387e20bfa748c30702a601b43364e8f82a601b44ef4cc59b523312661ca871591331622e87d5198a050c6614e8d9b7e0832745caff1d130bd40ba8e599cb232ec1564e71817a23dc73889589d0f198c742c12b09e23a0e3af880e9d03127c1cb83071ccf399c3364e7f8ebe10f473ec66309e139ee72187089cf3339448d80429cef0a6c0404e75880a32e405b4e73941a229a738c66313ae13c40b3875f1cda0a6c17180809cdf168439e4e6d954235b438d4e6b907e22fa734ca6f0b2a13e44ef8e6780da24ec0a988590b6212fa732c4bf02a601b2731c3f102ed398664d8491199b25d465b8ccd0c11386670c82869cbf30246308c6703a9397650d8e5b8fea038c3128ace9cb304f44ba4e5782ee0fc41d94e558c1225d2729cdcb09c539463538e4f9522091c3a4847d19a539366e984f90fea2b3c31280e3143603ec3e6821b0bee18ec42c85b1097e054c036866d060e1d9c537860116322a2c556826b1c120b92725c1670102275c24b8e4992b223da723c5a1039d3916444833a9bf731245ff8c6918c637ea721c3c31311390629081389c172ffc7054e3f9c0618126fdc7150c0637ec0e14e3d9ab6072271dcc6f042538e613f8e379276077442c89229c6b2c544cf84df198e13e43fa8acf0c4a038c50d80fb127538ce5e0844e9c6325245b982f298db357463683b30f020ce453e88b10bde35245fa8bf9188538be2da8be905a538b65908d9d06fa2d6e0c38b5b04f938ae6f18a8a9c5329bc2ca84f91c4f1fd449d8acf01f6189450d80e29c4b2c5c58a893b01f6286c0718625159e1fd427c8cc719d6137c323899f1c471b24710cbd90a69387e5568cdf1c3b180440b82c89c370a1c70ccacf0c4a038c50d8e1781f624ea70ac87b04d219cc5ff8d5d07161c5470381c89bdf37bc5894e078796381c0e14e139c0a2622708cdcb13961a845594e0f9afe24a2660c3970e52107c3008a6f102e1d9c6604e0d8ce624a2705c715038538265ee8be1167d381e50681e29c0b0f0c5894e03911229c2700c1390a42188a6ffc3f108fd37f650683d09bf729c44448b0a9bf316842e14df7867637d644482109be7084444485b29be31c246f7c3c3002537b65898deb87862c0a6f4cbe316322a2a66fcb35166e1a94545876719bd379e53786009bcb33442ca84f9037d378e556826a99a706fc4af81ab19a53786248831d196e377e18784049bbb37544044ddb851e0c3c20284a90c1225d26ecc5010cea12426ebc21b017a23dc4ac87ed15922a1c2d4865119c213941d884bb087a198c278875f101e04ac1724dd595b21d4a65bccb7032932e665c80ac9ba723fc6694cd1818e3342667c985199d37460518a4e9b9f1b7c1824dcd90ee13ca6e5c10f12b537262f182009b8f0ffc0194dc5872223ea6e1c591034937064fd86849b7f0a7c4094dbd8936030a6ddca690de936e6191889e9b6f14540974db5882e01226d9caa90e4936c61ae88d49b5f15540b64dad937a18fa6d5c2670fa536a622d80889b4f03f44a04da58b8e07a26d1c3df0029368657987729b3f0e8c4854d9d940e1a5a6cdc2b1105536662cb8cc29b2f06b46614d959402330a6c9c68d198536461548cc29b1f20846614d8d8e8a096a6c5c7450f8d36263a284529b0f330c23b86aa9b0b330c05086aa98b331646614d838bc2330a6c0c1ff198535fe1fe8cc29afb00c46614d7b95c6330a6bcc761198535de1c78cc29aeb23e46614d738b1e330a6b8c1a3198535be1758cc29adb330c42d8cc49ad7330c0f28cc49ad3330c1ed8cc49acf330c5778cc49acb330c3b88cc49ac7330c1cf8cc49ac3330c4838cc49abf330c2cd8cc49abb330c3fe86aa9ab7330c24186aa9ab31d140414d57945a330a6aac6bb1985354e1748cc29aa31d145734d4f8e8a260a6a6c7450bfd352e3a2841c9a931d1429583c89a8f1e646624d45884233126a1c04b198935065578cc49a7f1cac6624d3d86ca331269dccc5006a0b5a5cbcb97198934e6662876305ad34de5358cc49a6b1bdc6624d33864a3312698c8a1198934be28b8cc49a5b04c46624d2b92fe3312694c5fb1989349e10f8cc49a4b10646624d2399861dd46624d2199860e946624d1f921a331268eccc50b3e330a68dccc51412330a68cccc50d32330a68bccc50566330a68accc5105a330a689ccc3095e3312688ccc501a2330a687ccc514f6330a686ccc50e02330a685ccc5066a) (ReplayFast.packedGroup 6 0x3df43238e229f3b268c29c8311090e09dc45d824300d22d745a88b469f3718ac29c4f998a7218ac45d4f239a72311c6248b7f11ce27b43104ce39276086c31d88590b6212fc0a9806d0cda06fc1838e51188e31146258c4916fe32745e18f131bc6338c42983b70a0234e46968ee11f0e32f41ab89751e462f7417285f70f9a389407d870f14362c840718625159e1fd427c8f951f323d9c5a48cfd1f3618840348f9d17920d1411a89e711653c8e7918f21043618ec740813516322a2c6f183b71a5a2dac69c8e35167e1f341358f83008e17dc556870f0de60b943008f8d0b1a31bc2ef809f0e7e0cfc50a8ce70f3e209444981f900d222ec24385390a162b42671c93b043618ec42c85b1097e054c036866d193a0c1c6718c47127639447898853188a378c1db8d2d1a7231245bf8bdd05ca17dc3e68e2501f61c3c50d8b2101c6189456787f509f23e547cd86211f3a14e4243806513da239a671ce3519c61f341ab80470bee1bcc172858d0bbe027c39f833f1e3228527bdc6f30b1a177c04f873f067e28544ba8b6b188a312c5bf8ad10c4e371c28586ed0636369444980b7104a0bec75e879f0b52339c54381b90bce2b243f6895911ee125c0408f7b06321e4409482b70de13e765b58c4516fe02c43134f9b96422dac6228c4916fe22ec1a18487052214e421f86271006239a7cccb211a5a2dac69c8c47188a31245bf895d0c4222ec1a18487052214e421f86271006239a7cbcda90c813e5627084611ecd3e4e45b8ac89f231fb44ac4f8f96d609227c6c4e108c2335273ace750639392605e87ed1c913e2e671893b060e19b40368153097e16c442c863b02560b927b6c70b087a198c278875f101e327458d82e5025606fc31d8e350f9a17dc05e88f712b21fb45648a8706ae338c7b6893a9f1336dc62e8c5f06113e1e5dd8bbd19793e162838d130dd53d766d38f5c9f0705c458c841f15153e0632884e50762037411f8185060600bc340897b1132203c172875f19c213c42d486630e1610f27bfcdd7137238d40df4f7d89be2c544cf4f7b816e14a42f38b689ef3373c46f84fd16d1376e6ed8f77999a37727bac7dd087d3dce2fb82609ee32e846d38d0515a2055452b894d0f0633d468e891e9edf0e5c60b8c1114de205c3b38cc899b714045cc8b9d17762ef466d8cbd0dc60b5405b8d4103a13db642c83070b623996732866c9ed736cc5608beb0c2d3da64ae8f5699ab0e5c53788170ece33527b3c5951ba6334466a4ecb863a3b2c6704ddf99b6377c18e4f65843618ea66ecbdd1c6a06fa6a5c0c50e12185c11b832706be352c1db4cdf9832305c608839719be0b2458c881719ba2a2a65fcc9d193632de1478cb71baa32fa72ec0fb1cb93d8e728893a9ec314841ec4f5f99a2165427c81be9ebb236c7074b69898a35ac50e4b5f9b5a34e45af8b690c413d5e6d68d391ead352e5b5883d1a9634cc67c8db315a2371c30b8dc11eb7223435a81229eb3372c64982bd147e2aca7abc9471a5e18827aacda102453d4e4dc88529ea30a3c3714f4f834223b450f4f4d98b6317411b4f4b853627d43af812b09e20b943318ced08793d2619c8b0918e13d1e6cf88969e8b062c5284f43988e36b462c8b03131216b44338ab29e8336b462c84030b5939fe1e189269df72b841fd8efb09e133be1ab8e8b047e0614181802f0d0225ec677880f19da39fa666cc990922333418e4f3f887e3cf63ee83429c87390c4934f3b9d121dfc25d8e871c77139472c8e3a9e7339040054f3789f2374c3524f359126324c25b804e9e6700ac35b8ac09d9b06847664f318c560b62797ce0504893ba60d08ee89cc325d43048e6109513a3e25f8e8f076d3cb642c875f0c763cae407812a9e530fc40604e61993a39845dc8809063a3754793c405051e0c3a75fc94b0fc225d418e8ebf0f3d3c966a28b0e99cf339c0f94f1d8afa3c72790cbd917c23c82791cbdb17c63c8676a8e349c8b39145384f1f8a02121478ec67511de32fa78cc97518de3c640f94f1b9b6a08e278cc31d15da084c53b8f178f3e09c278ac7ed02193c4e10d89b904c238d42fb8bdd05c93c4615e86529e1f0c440048bbe9e1b252c2d44f0b913a077277ec6a106f23bf2784cee1095218244ba4ec18e1612ec2d4835712963b043f04f0792da0474281833914fa2c242d980eb0eba19fc6384f059b7a2c3a75ec94b1d7a1f82781caed01993c062d081d89dff154c4294efd98b6317462f8edf1dda13ea77dc663101e10f40958ced05c93be667085a89d0f3a1c1724e858cc63a141724ef79b9a1fea77ac66310ea097274cce9912e93bce49d88590b613bc605b8491196e1b8a777c40300d53bb66ff86fc9dd7198c278875f0536020405e8ae10f9223dc4ac89d71ce2059c2f982e30962032476f4ee986320172773c5f307860322760cc9d10120c744ba88ef0f3e12147604ee58a022024771c8ef09093b862be828f061e101418e4ec39bb6194427283b10e1612ec2d4835712963b0c3f04edf8a3e310409b4e518b8a3942727c1c51c9d3a26744801e997732ec3484cd3850e334a745ce8b0581396672c855c9dbb1c241e182449db7086c31d8e811632333c28e8e290f9a17dc1728be31c56382265ec57d19793ade75b89689db329dc576831c9bc7086c31d8e191cd21f3430085f705ca))) (q (ReplayFast.packedGroup 6 0xe5c0ee88170c023dec172812b101e1d7c1fd84f10f92198c30e854d19b2371c7bf8f8b1caa142c65c8893016e324c46f830d06ce390c5b44cd986ae306c66c4fd581f624ea7e9cfb705361d7c2788663087a1c2c2d489f51e9604ac7e8c2e51cc233827e7c7270c8a0edc7be89df198e13e40df4fcd9f6a146c1a380810f923f2e1fd829a9f9325745c28f569f8f217476f4fc584e60bec6ea4fc38a9a25643d887ec9f833414594800f19e93efe6a483f111613ef61268cf90e1e173c52f8b610f7a1c3c5908b8711cd3eee6db81129c431b241788b171c423df27a2c83f117e11147a24fb989ca194430489749c7738ec1724fb7805e3ed61818fb3830a3ec611f8e8b9d1603741d88fa599ae0c3c65f84e51f4a19427d7cf810d7a24ea728ce5112753eb61d884ba9cbb24ec72e8de49f571cfc7d4c09f1f4f177c677c58d1ec71bcc765cecb08aa3d8a7c0c1691f473e8c7c08f2119dd3e9679083569f4739847c04ecb808e1f3420a8eca9da73b4c3e685f717c60b92726c1bf17b63932769c1bf17b638d2765ccdd05c933ae70482e496732ce46754f699ed23b4c7654f6997c20b926f4c1bf17b239367be84f9198d3b2e0df8bd91c693c4e78981be9e3b2e0c6d38b6b13fe349c3134f199b9e0b427bdce0904d62f8c5568b19151537566ea88231baa33743e680470de616342ef809f0e7e30447bd8357067e285478c85011e3a2a644ba8cb7061e3b2c2d48a8715921fb44ac88f7017a086c31d8c0b1c1209ac5f1893b037e3a0472681350d4a3e0c6f48aad0a3a33744dc8f6910a53e7e5ee8f7d198e13e40df4ce79a820be42bb4f6994ea129c41e870f17223da278ecf1d0909375666e87cd008e1bcc2c685df013e1cfc6088f7b06ae0cfc4ba8cb7061e3b2c48d80429ef7302c5dd849119ba1f3402386f30b1a177c04f873f177a24ec4048f7b1baa285433a85011e313dee6088c0d116e0cfc56483570fda2d040df89590d4a23dc05e8e4c9c5336dc2f24cd789ca335c4ba4ec58d7a0ef2790cbbd1776376a70ccb19162e1d041888277168d3e566d489be9f1b37443f44cd199a20b2265ecbf717f2194a7d0cba11a0a34547d04cc99a7204445c282429c372f7417285f70f9a36840df8de31c36270c1db4dd39ebe06fc27c85951ba629bc3528ccf166a20f437f82c89bcb06fc60b8c1109f237946e98cc899b3337c66c4ce5886a138a75ecb851a7223cc21a886104863cf679e84649e4703ec7274f8b92ea375c30484a9080a0c7275fcbff1926315c38a81c306ce39cc0f14e1f969208d2660c397093e04d46608f7d05e2191c0b88b3f17be303c60a8e1f15153d9e5f18f831c113e1e6968e8e9e5b1c2c036843d02a6198c25f84f11e5a16c25a2cb9f17322ec42d7855a9d832ab43234ce3988e31146258c4916fe24ec67180bd11ee25643f68ac9116e28540f98093063a25d40288d07037e3b0459d8b4116862d147c38f670a0213e478c8ebf15da1fd417285a9019a2b3c38588930c4a10f40718663143613c407d875f101e04ac7c5863b13722f645ed885910a614d454585b10d9212fc0a9806d0cda277c18383b719aa142c6968601155a191c3878b2115a214e424380651176368c7914ec18afa0a3c1878ce3017a23dc4ac87ed159225d466b84e5076206fc6838ba117863c24770893b188e31146258c4916fe32741ab8ec1150e375c21e85a90c76198c75e8ebf19ca216427888250a021b8c0dc85b10ebe2b844498cbd097e0a6c5d68d4302a601b47c68ad71f2a1d640fc80b710a6179c4dc8e191c4a0edc387850b16423c8461c8c371b5e0f543c281df0f92020476289a50f2e0c6433f881b025228345334f219f423dc27cacce3017a23dc4ac87ed15922f0c7848c9d06ae2a1c2d48ce518963b8475e882511263afc2808cbd1276375c31d88590b6212fc0a9806d1f1a06fc58b8d3b175a15f414786e31a0e311c6228c4916fe3e5467180bd11ee25643f68ac917863c2464e8357150e16a46728c4b1dc23af441288931d7e140465e893b1bae18ec42c85b1097e054c0368f8d15ae2f6c5ec81b90afa0a3c37181bf188e3c8442989b91c5203ec6678e4f1ef6348469a8d271a66339a7bdcce3017a23dc4ac87ed15922f0c7848c9d06ae312c7708a870b523af441288931d7e140465e893b1bae18ec42c85b1097e054c0368f8d189206fc6238f2110a626e4712870f1642142c69d8bad1ca2115467082e5082a15f414786e31a0e2dfc7bd81550a72295c24387c1011e2df418a88609f2b0edc66989df1cd2386456784f9199e26e43128ceb10a6038c3878f9512462c847cf80690a6e0d0c52b82910f8210fc5be888b11cd3e8648f8d1303b633d42bf82f69f3f2b5c5ed8bd9037232745e18d211a5e34c46928ce7816e077441e82fb0bce1d0c39185f90932204453e84b1057e175c56d851914ea3072790cc4b19c602f447b89590fda2b247708bc31e1232741ab8a870b523af441288931bae18ec49d88590b6212fc0a9806d1d7e140465e8f8d16322c5c69d8bad1ca2115467082e5082a15f414786e31a0e34b47908f7a9f1b06fc58b8d3b175a341c6238c4516fe3df47bf8cc710a613e40fc89df076e34b42858b1915a23c866238b7f02aa14e47ce8a57090e1f0445d8b7d023e090a711ca570f822df2675ccc719d6) (q (ReplayFast.packedGroup 6 0x3b6a7a1cab91b96324c4618f429d9b36cc7664f339b663cca7adcda11eb5339e6e78ce696b736745ad4efd9b6e3bf2792cdbd1e4940a66de8004a04f370406950259b962aca811cdcb0f3940866e5872ea03f372c211501d9b6e0c2280dcdb709f540666db887ca02f36dc4b050159b42297a809cdc1056940466d1876ca01f36e4316500d9b7201c2805cdb9089140266e0855ea00f37044e450059b8205e2801cd9d11cd40066d185989fff368c01c4ffd9b5225f27fdcda90bf13fe66d0888c9fef373c2bb4ff59b7a151a7f9cdcf10893fc66de88ce9fdf36f40b14fed9b7a0d427f5cda101393fa66df89529fcf36fc1f94fe59b7e04127f1cdbf03ed3f866d984329fbf36cc5604fdd9b6608da7edcdb300b93f666d9861696372c6c26e4fd79b9e2b52783cdd10dad32de6e786a89983373c0754f8b9b462baa77dcda312093d2e6d1839a9baf36840914e959b420c5a7e9cdbd03a13dbe6e7837a9eff373c3a64cbf9b6611d27b3cdb31491332e6d982789f5f348c4814fd19b6e12927eacdcb02013e0e6e585d09cd337442144fcf9ba2015a59ccdd113213a066e887a29c4b367413e4cd99b66197a72acdcb10c1352e5d0891e99c336744ec4f2d96962442727cd9d0ad53c2e6ce86649e6b36740c34cc79b6e1a2a7becdb7103d38d66d987aa9e27372c0274de39b3a070a65ccbc315b53d7e69c8f5e9f73318c6e189c09c7731946e28814999336b46644e1f972e387a66dcdbd19b53e3e6d38f8e9e9b36cc7a64e0f9b4e383a736cdbd1cd92da66e78b689ab3300c6ac4cf59a0a33d2719cd3b1c653e166d08f849c63372c7184e2d972a38b27aecc4f1eb9335e6de8b99173a0ee468085b89e77372c1b34edb96d634cc5684fbd82ce275c4ac4fa58a4219ba7afcdad00d20a043104cd59ef6180466a8307037d3a466d4889c99bf36a42894ceb9cba1f3449d821b0bee18ec675885904d616c466f84bf1d2206fa706cd5b1b4e09a47064fc19682093403a8cf91f823d6c47882f910d23d7c7d28a991f9233e41268f5b1b82056c7de81bf1f563d8c765833f1236056c1268d051db63b2c74484bb087a198c278875f1a0a3cec3bf863b19ae38ec7dc8cb9197624ec05b8de31ca23c4c4dc829b1c6a19140404de390a635f46f1893b10b216c425f815300da3ee465d84e51cb238ec62486450e4e146c7be8e35198e1f3427c85f70fea277c05e8acf076e2b843128f1d1706189c3e480e31c722b446d282131246371c2858f351126089c25b83f118de22c40bb80c1197a35246028c071e15378e0408497053623dc57085f71bc625643e487cd0fda38d407d87b117ce09a45f48e4f0a9a0edc78e8b8303ba2b4413f830d0a1617e4449881119261c547964edb950e2b243f6895911ee0e3405e84970f92378c76d808117fe1914393851b1c6a0edc3e68b830bee2b441728c5b18be31746708d4b1caa142c1e18893019233627decfbd1c4a1f340df8e811c422ce427c87f5159e18940718e250c8e3a2425d843d0cc613c43af8d05163202f414d88f715c202044ac87c90fda2b243d88a870a9a3cec3bf863b1372335c7dc8853197232ec49d80b71f9e21646be8bdb17ce2fa42ac892315162ab43008e69076e3c745c18e3903ba2b44186850b0bf2224c4088c9302ae3cb2740c21b1da617dc31d8ceb1d0204d47c14fa59f4a0d5c3bf8c1b1cba1c2c3e6843d1faa198c05e81bf09e223dc3af895905361fb40408ac9116e246c7e88e211f5e0ef441f88bf088a062c5288ccb026a191c7b38cbf05c93f467de8645167e09ac65f8fd09ebf38847d18fb51d162a647e48cf9049a3d6c6e08b1900863d7c7de86471c4a1f340df8f7f1832306c6318c6518ce24ec7ea8a8b1f5e2ab41de8601107e3dbc45f8307088a19b40c5806d14a2054c66584bf026a16c47b38f8310b20b9459f863b0aa62fac5f3812b1fa6214c40780810ebe0fec27887c90cc6269430e8eef1d2a15327bfccf9049a3d6c6e08a991f923d7c7de80431c4a06fc5a08b1906ae3dfc7d18b35026a3a042a988531f5e0ef441f88bf088a062c5288ae90d12208c1644f7f9ece3dfc7da8e8b1f4638943e682e50bee02f459c81bf09f2056c1268cf91a0a2c646eb8f4b02563bec72a8081101e1f243af89a509e2198c49d843d0c3a12ec2a68f8b07620c3c65c84e5016e39646608c471afa368c52f8d9f196e1cc46be8c591782325c26d8d8f1e0d32de65b856d044225947a083d102a21ac423885d91b7630242de4cc190a6154c42c85b1097e054c036866d13be0c1c6608559076e2e0c5688dc70426142c4498c4b1ef2390c79a4f7f8c7626e44298fcf1c4206fc3238b1917b62a2c5568601166a24ec42c85b1097e054c036866d060e0e5c40b88230591336664989869e5b0dac1e18f42997f32fc49d8cdf061e0c1c66b866d0efe3cb26f5cdeb124d3f3e66083070cda01b40a984bf0b62216449d4e259c4a06fa7afc04302b63d7c25380429ebf2cd41648f5f035e214a7eac93b043617dc31d82e510b206fc7bd85b10c0212fc7488f6e9e973edc7a5821a9f9b0f0c4084f5f9f4639447da8e8b1ebe1fd4567862501c6286c6248b411a0a154c7898fcd1faa3f4c4dc80fb12753f5604087270c8a3f544dc81bf127621642d88923097e054c036866d1f9e0c1c78e8b8315a2) (ReplayFast.packedGroup 6 0x342452686110e6546962df8a05019d468e1f884ab019d468668486e900b21cca8cfcd070c6a1e0c6a5519d9a1218d42158732a3372f0444485031d2d3ebe444876b1f5d46664448827019d465e68381db1a95465668383b51a95464e68381cb1a954646684822f0e65463e5e0811d1d2d46365e083131d2d462e5e080af1d2d46265e086e71d2d461e1048faea30b1a4c0674ce79a6e339a7acc8c318963d627bcc49311c23de25a2c7f916522d12703cc4f1b4e36045ff8d5b1b3a1c9c29d89571c0e0b4a7a7cd5b1b4e15647a75183980a367c1904f47980a3d1a8c0cdcd0ce145fe6e68190a2fb36c462e819ea2f731746d889f0a2f32dac6d387b6a2ef2dac6d38ad09d572e7c7554f1b973e3c6a8bacb991b8624228b9cb991b8616728b8cb991b8606c28b7cb991b860e828b6cdb1042945ae6d8840ea2d3370c6318642965f367c5978936a2cf34e46d68068a2cb34e46d68440a2c72dac6d38ad0a2c32dac6d38626a2bf34e46d68242a2bb34e46d68620a2b736b462c85aca2b3366c5fb8570a2af356c6d389289c7b369c71e51559ab6369c50f4e2f9b4e356c71751539b4e356c16951519b4e356c2da4e0b98ae3674705514f98c6370c3eb4db598be36d463488329667317c6da8c69057536ee6dd8b33152d356668188890f9635628a6cd03136e35628a5cd030c7235626a8cb2d040a3542679cb3319e5362e6d78c5b1b1536266d78c5b1b1136366d78c5b1b193e0649d81dd1f021af43c54f2392763c8c0ee4ec592763e047624e6b876e39ac222857299a70edc66980e30c493a960df8ea50d493cde79b81be9e8b3d140df5149837e0c1c1cb5147837e13e42ca5145859220f4344851c999f0b2441e8817199d3dce164868902693c0e18e8f0311253c9e793831c9e570c741ce832e9f530d5c2a68fa9150e018a744c35700863a2425d4fad86ae13947d64cc399860d5a7d5cfab067e0d5a75cc16704ba3ec475c4cef82ce097467789d702193e9e7d3827b02cd3a860b38fb11d413ece7d986dd04b93c5612e8f1519dd3ed617287c91f6a0fec7954fb785ca02047db89f50255394617288531ee63942741c2e51d0604aa8a1c0370d49450624880b70cea221275bceb709213b8e05b88091dc622127a8cf51016d3a2e745861d0a9944fe3d8854c9f971f240408fb51f9544f63e480811d962b8424b513b8f922b8405e4f639ec60e343e44ebb81023aec7654f1792ea3c5c1094cbb92ea224c65d86089d373a6c4ba513992ea01440495137938e084a72cce59042544d602184e50efd3e8e021894b12353bfe7d18efe96fb1f743198b7c99eb1f742738cf4a2671f741a451318fba1192897c7dd009944b63ee8ac2a2571f744604d1f8c560f8468f51298c56040c67a51278c56092a892c62b156d448e315873aa24318ac14b511f8c56096264fc1511196327a638c1510b8231c288ec1511621446e0a88682a23314843788128a22f14840f08c709887148408d8c429a9314844178d48a22b148448951138a420102888c52106d1443e290849ca21b1484251510b87860c7c094510987860f5c6384d6f878602146b74b1b87861b1c58d5107878603546a4510587860dfa881c3c3109944061e180c4a1ff03840b08b7c968f03844718b46a1fb038417b8cf4a1f7038454650f981c21c4a87bc0e104812efe5268935177d43d652685c91a3d43ce52689af16f938ce52685491c6543c65268564a1df293413650ed949a0562875ca4d0e2143a65268344a1cf16fc1328d6ea1cb16fc4438c42983b16fc2d38c1ca1c716fc22f8b1aa1c316fc0d98d48a1bf16fc44150dd8b7e0a8286dc5bf13f132e61f88025197143661f88631193d435e1f8850f025143561f888371839434e1f8885f163543461f88578a19f0fc40d350cd87e203ca865c3f1142143261f8875aa18f0fc424a50c587e22b32796c6e907563cb2861c6e904ee2d1a860c6e914b142fe3748398a17b1ba44cc50bb8dd21bba85cc6e908a142de3748842a16b1ba42ab50b38c6a0f3c5df50b18c6a005c68f50af8c6a19745a350ad8c6a095c7194e1f8c6a265c70f50ab8c6a253467a50a98c6a2bc2853c6351095429631a82cea14718d439650a18c6a052a84fc83d05460ca284ec83d093e147284dc83d14de333a710ca8b0e1e107c0b84ec195161c3c7608e20a13322244d68c9ea12f22240088c70a12b22245178d6ea12722242f78c42a123222415f8c1ca11f22243828d48a11b222446c508b91121332844c8890369421e444871ea10b23447195083936238ca840c1651c6541fe3ca8e32a0fb03d45df507b83ae2efa83cc1eb1a3d41de57a8d1ea0eb0d2c68f507384a62df2838c44d16f941be29f8b7ca0db2bec796506b87ca3cb2834c9a91e59419e0a38e1ea0cb14b470f50639166387a830c6151c3d417e3178e1ea0bb27445a3505b82fe2d1a82cc567168d415e4328cf4a0ab174c67a505380ea33d2828c4ed1971413e4a88cb8a09b057c64f504b869e327a824c543193d411e05c8128a08b24f463850438d7e35ba820c4591add40fe4b58c42a07b06ec60e503b9426307281cc08b163540de1778b1aa06b1a6c6a45033956a1f82818c1f3142940be47b80bca05b135c1de502b893e04d2669cacf19a536de45a8339106e148c2538c1c9ee33e847b84edb9b4e)))) (q (q (ReplayFast.packedGroup 6 0x4a3e9459282a4e339948a4528398163dec6f38ea51de63992945cb9124ce498c76c8f7b1de639948a4909d1a5e49b43de87410f663b848758f5f22ce3b9478781f91d4e4a2c71f8f58a51b3044676843d1cfa302c6e08f7b18c2316c5ee8e991d8a3b847a287bd15322ba493c821b205e3e449469279043640bc74c8ee115323044676843d169237046308c5b2506399491e8d2f1c8a21a47de8e6d12de44349458cbb17263d7c8b381f91bb54a3684e909f2292450c9448e65247a2e4494692891d323b843de910d24fe4a2c74f8e2d19754a364b786231cda3ef49468e9f09d6065c716913f1976230c9459285054e34846928d2d1c8e43747c08e6b1a9a31441469156a51b317462d8bdd134a4a3415380c921ba3abc938528d97223044676843d18be316c4518edf192e2c946ea8ce116ce14448b28ef51ba22604035528b98be316c64988c311453916697902f1f223b1474c8c1119da10f473e8dc118ba318462f8c5b1d3e269493f896f1ce20be4478913f250a2e4c5c58cbb1cd6324c2ee88a31c8a3f62944cbe31c124a1e58c8e20a50b188c7708a990ede3d7c8b38dd100d608846ea8ddd192e3d446c79188a5071ef45f18e09229233548158b3d24da3882940c00f23d149fe4d29272a4f3337431d92791ea549f66088cdd19863e44817821b0c763d4c93c9268a4f745247798e64a4f32d247bd8e991de63b847328a99229233547e4909ca4ef2d246088be31c12208c06592691e423a6477087bd18de330c7c8902f043618ec7798e65229233548158b3d24da388293ac6d1249131be63791e6a4e73a748878c5d18b62f74938cf4d24df3f641938d4e9ecb39948178f651de54786676843d19ba3e9c7de91e1198549b65c3812d1e1549ae5c3812d19c149a69338c6f226e3e8a933ccdd1f263eac7c891e0a4cb16bc82951a39a12468a931d03118de3c5a930d01524bf448445d525d851a454292dc5cb11d201aa92ccc151826423a8bdcccd0ca1493e7908650a4af2e3c5c9923d1d1d49461b1846300d5492e6c09150a49b3eb43288e991dc20704594924d19fa414a926cb2916323eb43288b811d323b840e0924d1a86464c0938cbb1e4e2ee46ee8e591506224473a85e70dda371c69d924b1a0e30e46d98ced1d120bec8298cf924a2408492b8db924a9495e928902110821ee47628ec124ae36044f1924f248a0f1472390c921ae001c5f5917aa4af39ac8a49252a2f73de48bd5251865626247238e7f16d249446c09244a4ab1ef45c3906f11163cd2929d20514ea4272928c3370f4e426c75091471d0646ec747524f9b02454c723832b000e40844ee8b68a49b3a64770892b170237846ed8c9119762e243fc812719c9492e7d686511d323b8450c91e8a49315b48ad5247981e30346a4524593c64542921c12723d5490659d8b411d4a334291fc40122bd48f677f8ef29c9b305c86c4de99f3e37a4726908ea47733047218f3aa473451c79b909b181628dc66852379ba248cc65d8c4b246b1a84812523391e607e47bb523184d2270c84e8ec0a45f3aec7c8870b198610f46758e7d1d3d48b653a898b24573a946684e4b8b9626941718fdd1cda223c72f4ea3a28e3cdc6058cd09f633ec40ef87851d453b2e765800f0b5e392a678ccf11d9548a652e917ea44f3b5472892271c2e396a913d1471642489c8e78b211a0a34e42308cfd24521ecc56590eb1c3e4594088811f21e62f3c5df522999fa11845908d051a72400c4f6888b22ca0d0c67a8bab16f9489e6688c0b1e6e13844ae812d22ca0d0c7ba9002a3a345248e852259a5a4582911d20f1c1d488676c8e9aa43f3e4478a81251d7548768b0921b9006400a8f2cd4523c948664578231242f3ef475d52159b1238d2909cd2f1bad484670d8551241f434c1e2520da006482e40192099a5a4582903cb21200548168a48e1ca4072e1c54c87bd2403400c4f69164a3ff39f4817913b23fe47a47de51ff9cfa40bc89d800f1f7947de8a491f6a3fb31148fdcd811c5d47e679b9147166a33428fbcccf23e2426a8facc491b0238328f9d02b15d2450c59a8f72a3e32cd47524fab9f263eac7c8902f19d547be4b99192a3db1a5471951eb9a8e464a8f4cb291a02414a78fc57d1e3d479e72c9134a3cb40a479284c31b75478e70b8e5aa3c340bc8e651df953215f487d8dd91ea2009c69e9084a3bb223c7f451db9d063dec8de8ae91676451460591c2a3b33a6c8ebd1b11db147568a48b41167647428e9cb9f173246dc89d51d1a136333c6058ea4a39f2d0479b8b3b1816451c66851cd84363b5431d91cb9cce46d28e4cf7b212d471e59d8cd1237a2d048a18e1d1ef63a0c75291c58c76399a8e1d1bd1682450c84d909d1d4a3dec7328e83237547065de8bbb237f3d447788c991bb92f7e77f8ef31cca2d0459d8de7236746cc7524ec19d822f7c387872902e12f7e5ed8bdf167d46f67628f44a37718ec77951b99af2455a8dbc17316f627128dacb41167633528d9d149181638728d8cbbd177615f47564ec99b66356c7644f578c9236745c88f571e7e239a70acd9d1b4e38528d7cd391b5a10043104ee98ab236cc7744dfb9b3a324c6fd4e119922312c7084d4b9a0e1f740068d4aa35b341c3158b051a9546ae684862b0f4a1cca74bcbc102a2296c74b51a99a0e29341e98d4aa34f) (q (ReplayFast.packedGroup 6 0x399496a87bd15d23dcc96e9288a5c33fac6b68cc0a5bf3c847308cc2a5bb2e445908e24a5533b147a252dba5b64aa473292cb843618ec77952dba4ee40bc7c892db2552399491e92a724ce498c76c8e6525aa4b2c94487bd25ba2e1c96652dda54e499c93192771db2399496a92cb25121ef47bd8e1d25b231ba96dc70b255e4b6c21e8eff1e4239f48e388a924d14b6e8178f9124ce498c93b92a71db24aa473292d50f7a3dec6618c171d8a3d1457492db1d8a3d149339263254e3b6473292d50f7a2cd48a1902b25122e1c96652db9c3a3dcc8a19289164249aa96ccf0b1d8a3d14454812d22854b5e350901aa59749dc7628f4515d240ac7b98b35228622a46374e4f8f5a3f52785cf0b16e2393a96ad26724c63b848eb8e991de63be431d821b205e3e446618c9b193a3c7a954d27719ba46d48e58c17255249dc953914920564a247bd92050f7a2e1c96652a99dc23a6477c8cc31f2240bc10d8f53115249a2966cb231c494a9e9538e991cc23c8493b8f27259a33346ee92a91cca3bcc31d821b205e3e4466192d5254e3c847308e9924ee4b347938ccd1bba4aa47328ef30c76086c8178f9119863b147a28f7b25a64b2a96ad23d035e31ba969ce991e4e33346ee8ee1153234bc5c28f5ea5533a647708a9923964aec291813b255234bc5c28f5ea553337477f8f53043640bc7c88c6f255d4b369538e611e4249dc6ed92cd1cca33748e5852302763bfc7a9821b205e3e4463792aea59b3bcc91e863b035e086c8178f9118de330a6edcb851d323b147a28ae91dc22a647bd8ddb1b864b348b391651a2a344c697907f16f6417c70e914512ba08a48a14ddb9d323c9c7708a991cc23c847bd8ddb07764aa48178f9118de330a954c21b0c763bcc7329205257633dc697916724662f246378cbb20be330c38a8b2b1f223d8a6edce991e4e2ee46ee8ec51e8a3b8454c8e6119da10f46e08f7b17c631845f08c5b1bb631bc34785232396435493e8e65081a110c6978ef31cda459c31d8dd1043601ac81782211f223ef4478913e9bb73a647938bb91bba3b8454c8e611e423e7c72d8f7b19863e44817821b0c763bcc7329149240a472c61582290a4630b484e8d2f19ee376c8b38cbb1ba2009c5e48e7520be2cb45958f63235e0af49548e370dfa045c65c52d18d2a4af2967cd8103fa48ea966ce991e4e2ee46ee8ec51e8a3b847308f211ef637449198cbb259a3b147a28ced087a39f454c8f7b17c62f849678e651de618ec10d902f1f22330c63785232076390496392bd1c3a3f248a152cf98ae3dec62f8c5b240a472c67b852320be31bc5968b2b19863e4415e8f630e2a324c4c38e3f20494b3695d8e651de618ec10d902f1f22330c965cc6f25931a3c291927ca58f3d6489d52c59dbe44ea95dcf7b2292472c114909ca54f49dc6e0926724c63dec6308c5b1df21c2c76c843d1cfa49a41dd868f035e148c8e391cb1cca4afc762923d1e8a49f47798d2f0c76086c8178f911986319464d8c9d1e3e2a649608ddd1bb22e148b38dd1004e01ac7a886230f6a3a746fa8e6d1f7a21a491792a707f24aea961c4ad1a8a41fa960cd2f170a3d7a95dd26724c64aec76c52bf8a46472c732870b087a39f48e38c6319863e44817821b0c763bca95eccf71656417a95dd1671ebe37747938dd903f23a9a95ccbb720fd4ade689905ea56b459c5c58ef31d1d4ace64e8c9b25633c9c946d28d1bc1472e7bd92951bcd4abe9578c172396330a957cf7b1bce3bcc73292959d4a2cd4902528f9de23d44946cbb91bb949f65749145213a2cd48a152ad9672456a955cb8512ba4592948cddd1bb149de6088b4924ee4a44253832d255649a49568e64a52349dc6088b4919ba3dec9488a7524fa3b147a28c0b229239948a18b41253549f6815928924fa49a45c88b4918223c8474c8ee10f7a31bc6618f91205e086c31d8ef31cca33540968f0aa4fb3d4c91e8bdf043639948178cd51f22330c77c8e991dc21ef45c392a0a52349dc6088ced087a39f460591bd252249dc6108c231822337493e928d1df2330c7c8902f043618ec7a9928f251249ec815527da4ee31bc93e5291a5224a6481591491cca48f494a8a99252d4ab66088f211de618ec10d902f1f2231bc66152ab99ba3dec8da914919aa42749348c6f1d32330c7708f91153240bc10d8fc91ea5376e9348e991dc22a645c98f5f22ce07e46ed52a998be316c64988a2a54f317462d8fe10a363f62952cbb10f5a394a951cdf71fb94a860968f0aa53f3acc40d529da4ce498c8eb9294a5373044779863b043640bc7c88c6f19854a666058c1119da10f473e91bd1692337494492991ea648f410d8e65205e33547c8926d19861ef477c8ee11d314a466058c1119da10f473e91bd25223dec84e909f22924a24732929924794a465748ec51e894a5e6058fc922863b147a252999ef64a648a48e65252a1ef494b863b1de54a6684e8c11253234bc5c28c1119da10f473e87bd153249b48ae928313da18ec670929104354a667708e991df2330c7c8902f043618ec9418fc91e7e49b294bcc1119da10f473e8c0b043644ec7628b251e8a49ac8a1529598223b8474c8ef31df218ec949ccc31c93392410d5291964a44ea8ded26724c63dec5a091bd17be470c8eb91431a5e1ef454c902b25122e448ae89ed1e15) (ReplayFast.packedGroup 6 0x31bc66152f99ef649dc903928925f2481473292cb24a63be497c8dc1205e3e449578eff24d23f168178f910e1610f473e8db91152280c20191c71986318c632806b0c46443493992c5051648ba929d2a91ef64be49028e651e423984779923d0c76086c8178f91198631bc8f0d02f19da10f473e8db91b823dec5f18be11152280c81d927d221a49cc74f828b10d244ec96285cb1f794be697c8c23182236e46e08cdd1ef631746308c5b17ba3c848f08e991e423044676843d1cfa308c6dc8dc118c2316c8178f911986494c8178f91182233b421e8e7d184636e46e08f7b18c2316c14581151d3e31bc77a8a75104649cc91e896f0c46399473691491f7a427417c88f11cea3f1489f5253a58a0a9c0648eaf1da239b47de8c6f21ba3044676843d1cfa37047bd8c5d18b62f7453a8823247a39948a4925310d249bc74f51e1843618ec7a98ef310461bfc7329149213a4a6c63792df1f224bc415380c921ba3abc7688e6d1f4e21a4937922ea5f3337497c8ef918223dec8178f9119862f7c4119268a5f3086c7a9882324d1476e15391db01914bde7578fd8a5373a647908db91b8231746308c5b031e0a2c65d8c6f25be48bc939896f0f2239b47d382f911e239d47d48d7d06d60fe47ec8b6919820cec4b28d8f2131481e9548ae9240e40ac7b99149181639948a18b4125ee4a6a903cf7b240e481497c91e124ce498c76c8f7b240e481473292d51c3a4a2493b8db91b824bec76291e124d2478477c870b087a39f46e092772512391489d8c2d184e305c8178f9124ce498c76c8f7b240e481473292d515322e449548ae91b72262c8a28d2f22ce374476d8e9f24fe025c3118ce900d644fc2e588f11f794bee8178f911df21c2c21e8e7d15324aa48a191c725d6330c6318c6525564b146e88e0324d21ed403552f9843618ec7798e64a5ef4aa481591491cca4a7454c8ae914ea4a5c84f52f59d4e4bce4798fe383f24a42722cc29185a40bc77c870b087a39f46dc8c5d18be316c5ee828b022a3a7c7229268a3c3499c9318ed91ef6481c9028e6525aa387494492771b723bcc31d821b193e39847908f7b240a3994779863b043640bc7c88cc319da10f45c892771b824a1463792a7985a30ac7308ced087a39f47bd92051cca3bcc31d821b1d323c9c93392631db24b5454c92a915d2262c8a28d2f1ebe459c8d78ddd1ba248cc7c08ccd1976009c96382bd1cea413e7208117209d4a166148c2d205e39f46dc8c5d18be316c5ee828b022a3a7c6378e459dea4b8e4c59019031a0a248edd0dd1d5e49be9378fdc993f3984676843d1cfa3a647938a9925124aa46d68be317c240ec81e90d522864434720820b25d63d2c89d92c52556136c9198c9f258e32ea903d28924ee33746088c23240e40bc7c88c1119da10f473e8c231d8a4a245c8926724c63b6493b8db91b8231746308c5b23b63be46378e991dc22a646088ced087a39f46108c2318164a245c892a924ee36e46e08f7b18ba317c62d8a7525b64b8c74c8ee115321ef47938c1119da10f473e8b911a5e459c8ae8f5f2466377465d8ccd004e3914697902f1f223044676843d1cfa2e446dc8dc105160fbc89d92c7227e39049424e459c8a44ec4f692a6a5c742748a18e3f1d3e4b8c89d895d1dbe45740648d311a5a3abc73a8e6b12ae3f628edccc3236a475c732824d15323bcc31d91db205e3e4496f8a7524d1476e8ed8d2f22ce374476d8e9f24e625bc04b8e6d23c20be467d88f12382405489f8d9f1fc60c348d78f80a40f086c8e6863b240e3be474c8ef31dc2399496d8a7518dd481e6618f91240e2e446dc8e991de63b847328cd525d64b9a903cef31cca4a245c88f7b22923354096920714ea49a2903d09d1f920d0c7ba9206a5e3317c62d8edf1ec54bbe74792ed9a5a458a7e2cfc5083601aa973ce991dc22a647938f9f18be316c7b192ab12ba3b7c6e8923322ba206c65d8d311a5a39cc6258c931cea3a3c0fe8f3aa5d71ef45c88b25025a400a967cd1320a5375662e8c5f25be32ec63786a11c2240744c08dd4a58b317c62d92c49db7499c931902f1f22330c8eb815b236a377c676843d1cfa36e46e084ef06fa0a2c434846b1db63a9c89d91e1238239ac6258c931b264b3a971c7bd164a04b48014e3f9d323b8454c8f27205e39f46dc8c5f18b60df4145830b197644ec77a92ab1dbe324c71f9236a5b72a647bd914919aa3f2484e52a7964a400a93bd277254e4b6c97192e925c62cd4954902b2292450c7328c171de633b431d843d043639f48178f9125d64aa49718b352056450c60b8b3b205e3e446618c6f205e3e4495492e3166a40ac8a18c1719da10f473e926724c63b648a48e6525aa30b46138ae91b82318462d898b213e21a41f78fbd227e33a436a8df525c94bae74f92eb254e4aa49718b352056450c60b8b3b19863be474c8f2724ce498c76c91491cca4b5454c824d19da30b46138ae925b637044c5909f19ee34bc80a8a29227e33a404b9273152632ec5c292e6a5d74aa49718b352056450c60b8b3b18de330a974d26724c63b647bd928917222c8c96687bd0f662b2c77092d51d3239948a491cb177e42744c59268977f43ac59d8cf71a5e387c8b38f5f17922efa973d23322cd4b967368dc30b964af489d52e3a4ee4b6c95392a924ce498c76c8f7b240a))) (q (ReplayFast.packedGroup 6 0x40ac84f9143123a33ec74a4ccd9a623d7c8b38ddd004e333295fd1db25894a5e9548ae920564a5c84f526f99ba49bc59d92bf1e4249dc7248e091e424afc9378b4925d938269378b49239639947049277205e3e4496f92689c13086c31d8ef29c93305c09d8e48a4ef3c8495f926f169231bc976c1af0a4648f473291ca9e433c8497692771cca4b9410d863b1de549de9768f21257e49bc5a48b3b24ee33747bd9149239640ac60b8cc31f2240bc10d8f530c0e42747049268a537330c77991e19f22478431d52e5a05e3e4496f92689c1333dc59d8cc31f222cdc7048be31c422c8c6dc8dc11d323b84972905f245e370c8ed929b25e14bb6790926724c63b6495f926f16922cd459b8b3b24ee36e46e092a919ba3dec5f18c6118b6382493f91cb2286399481592d51c422c8c976902f1f8a3e4477f92aea5db086c6758f531986280c7c8927d19ee417c6e192e5245e49cc8ed896f25e239b44148fa6a4ff305c4548e49998639247a951e1a05e086a790cc6f1df2398495f926f16922cd493b92a91e423994779923d0c7622a410d914323c249fa790cef91cc233b421e8e7d257e49bc5a48b3724ee36e46e08cdd17c638248a491cb205622a44c58e211ea62c8c10d902f1e421bf48ed8dff1d3e2e1c96b527fa0564a2295fd2bf24d249fc976926f1692376c96f92d31f223d9495d52bfa4fe1c2c21e8e7d25da499c9318ed924de2d2459d92771b72370429192bf2592472c6978e6525aa3bcc54c863b043640bc7c88cc318ca326c64e92c11bba37645c292d122ce4b146e89292a4ff4bb49378b491df2376c9698c6f25934aa49648f7aa5db4bb4934926f167649fc93392631db24bb493b920319d6330c5a4821b0c7649c497c922f166e38245f18e21205a36e46e092e324de2cec93f926724c63b649769277240633ac6618b49043618ec93892f9245e2cdc7048be31c4236e46e081151e2a2f748e58ef31cc94b8e971914919d2472a971cf911ec62c8c62e8c5b1cca4b543de815b25c64bc406491db1d5e482c7ee52e39b86172c82f8cff1f4d482e5c88aab2006482c7354ce999863e447b18dc11ef6309c616898b213a49cc8ed809725e233a42e58fa911e23e9a5eecc5d18be316c5ee8c2d18524b8a97cd2691f2249bc5a48b3724ee36e4933926317c63824710837d05160c2c9728f631e2a3b8496a8ea71cca312c64986a1239630b46148f891dfa4be44f05271a0563bcc93852038e1610f493392631db22cd459b8b3b1b824aa45f18e09205e3e446618c1718c6319464d8c9d2566450c78f902b1c4249a4900cb2317222a643de8e7d1b724804591902f1b72499c931818f022a3a9c77a86a11f1237fc221806b1ba2480a900d2c51c061ed40358dd124014bb693f926f16922cdc59d92771b72370462e8be318be382474c92df1dc23e443de815b205e086c31d8ef31cca45248e5902b1eee30b46148e2117222c8c972922f25de22d46ff90191e2a27dc80152ef9f3e317462d8fdd1fb22aac6e392eea5cb2c8c1fb8cfd20a549fe93f8c6ea56f2a645c88b23256e459a93fcef924de2d2493f8ef91cc233b421e8e7d1d323b849378b3524ee36e46e092a915d2318462d902f1f224b948178e6119da10f473e8e991dc2056c762926f16922cd459b92771b7237049548c5d17c62f8462d8e091316472c8a1903b20563a747d28e2117222c8c96b8e9f1fba3f645558dc725d94b967bb9143184e30b49728c29185a309c8178f911df23984676843d1cfa49dc6dc8dc125522ba462e8c6118be316c76d8c29205e3be47308ced087a39f493792771b7237045c88b23250a0df418592d7227632ec77a89e11926312c35092f91df93b6e944909f10d20fbc7de913f19d2025c36a8fa51bea40647368ef50b96081c89d52e59d3e49cc4b7809719d244fc8ed8f212512427c47892e51f7949fe10d863b1de639948a491cb13163dda790d02f1df23984676843d1cfa3a64770926f24ee36e46e08b23250a44ec96292cb9b86172c82f8cff1f79476e62e8c5b17ba476a97cce73050640927bbce991dc22a647938b371ef62f8c704902b213a388467b8d2f17222c8c82f91671ebe2f247bb52eda5da39aa96bce991dc21ef47308ced087a36e462e8c5f06fa0c2c8018cbb1dea366c96b526fa4de4aa45748f7325f24b2c790926924de4aa45748f7325f24b2c0d78eff24fd3c867bd92051cca3c847308ef3247a18ec0d7821b205e3e446378cc2a5974aa4574926f1ee64be49658ef90e1610f473e8edb238e148c9344edb9db64b2c77c8f7b24de48147328cc31f2240bc10d863b1de549fe9378f7b240a3bcc7324edba59649a49548f7b24de387460b9143240a399493392631db24b5454c8ae91ee64be43478fc922894bee37e8dff20314a4e03592079c061ed2965d2a915d249bc7b992f91ef648147328f211cc23bcc6ed863b25a6086c8a2902f0d1e3e446378cc2a4df304466e8f7b24de3be4965926f240e129c93452cba5964be40658f5317be4a4a929cee71cd949be6088cdd1e4249bc74c8ee1153230447bd9207094e0cb4929821b0c763bcc732914919aa3f2484e526fa5964be425380cb1ea6086c8178f9118de330a929cf21205e3e446378cc2a59740ac8a48e651822302c762923d1e8a208c8a18b411de618ec10d902f1f22) (q (ReplayFast.packedGroup 6 0x3824954926724c63dec6f391431d4a40ac73292891db2478496a8f771c222cd47bd8de71d4a399493392631db24b5412692a9228640ac9448b491c1249bc97492bd1cca4784934926724c63b6496a86612402086c31d8ef2a57b49f467b92129eef4abc7bb9269140649f467b92bd122a414a7bbcb351ef6379c7528e6524ce498c76c92d50f7a2e1c966520196761c2c21e902f1f22330c6318c6525664802708ce091ef6384460592051cca47847bb8f7b1c22302c9028e6524ce498c76c92d51c1247845bf92890e1610f473e926f25522ba45b1828b24d2262c8a28d2f1de618ec10d902f1d3e39142168f4d1f792d8e5c88f7b18164814732926724c63b6496a87bd164a38927bbcf7724d138467048b7f25122c9493792a924ce498c7bd8e111c122dfc94492a924ce498c7bd8b631db2478496a926925d6499c9318ed925aa093493792a91ef629d494d9143213a33e490952eb9c3a4bac8a14b6397222c949378f7b1cca45249028cd516c639949758cd496c73b8474c926914ea42745b18d2f16ce2d848ae925f1f092d8e8018f5700ca2d8c8908f849c234abc7088b2524de3dec41186ff24d23a6496f8ee11f221ef4126902f043618ec7798e65229233548ed909c9c23481470e8e6522863b648f092d524d21ef41268a0324fa476e7c28b61170e400a94dcc1125354b5e79f92aaa36b3dec8da92051822330a957ccdd1ef63bfc7a98bdf043640bc7c88cc318224aba8f0d2df23c23bca5bfd2a915d240ac7b991491822302c732914325372d0494d4e099c122dfc96b91db1c224a2495f8ced115231ba676cef91cc233b421e8e991dc233747a9821b18de39f489d902f185230b45c38b231b721ef462e8c5f25964b1437e90031bfe27dc93652bfa3b638245bf92d71c224a245918db916922cd477c8e6119da10f473e8e991dc23dec6f38be317c23a9481d8e65221a3bcc31d821b205e44ec96292cb18dd49b680c8ef499df264c7de4e11966a4aa4815927122863bfc4548c6ea50b34cc6eb51dba5ae36e45bf8b491c123be47308ced087a3a6477092a91ef62f8c5f091db251204540c78c6f19764a144548a03080640ec81e927d1c824af49688dc3105237847088c911d2e365c6775285a5ae38245bf91db251231bc1458b491df23984676843d1cfa3a647708cdd1ef63d4c91e821b1cca40bc74f914923964a144c5842d213a3ef441492bca3b72cd4954902b24e2450c77f88a918dd4b5e5bf8ef91d323b843de92d716462e1c71252d796fe2cd470492a9251240ac93891431dfe22a46375273988e0dac0fe8dd5a2b637b492e4b7f96fe31ba62dceb51c69318667c92a79652499296ccb870f7a2c847124b7f9c123be474c8ee1049a1ef47628e6124de4aa45748f7b17c62f847bb8b7f1df238247bb92d91b723984676843d1cfa3a64770824d24de33747bd8c2314ea208c7a9923d04363994817914919aa3e44815909d25124a9c8178db91df23984676843d1cfa3a647708c6118b60a2c6ea8e9f1cea34dc7a68fbd085a39b4939896ea54f4b145c386fd1bfe4a9c59092d6a54f3a7c95391daa5b3382477c8e991dc21ef496c8823247a39948a48cd5205649b494452d99c123be474c8ee10f7a4aa45748f7b239638747b98e6525124b6491e4b7fa39640ec70e8f731cca3b3c8a19289247a280c93e8f8516c216ac7c08cf9164235c46eb90031a6634dc5bf8b951cd639d465d8ccd83fa49727a6c24d19f63d527bbcf7b181622a4902923d1cc94a9e21685630a523ef489f8e7519f6247469b8e949c1331bc7048c0b1df23984676843d1cfa3a647708a991e4e49bc9548ae913164a9c7bb91491cca3bcc31d821b205e3d3484f92e9251236e45c88b23199a39d495f8ef91cc233b421e8e7d24154afe89d92bf172236e477c8e991dc22a643de8e6119da10f4793837d06164b5c8018cbb1dea27844f68c931ce648dc8b252bf9d3e4b2c29492bea54f38246058ef91cc233b421e8e7d1d323b8454c87bd1e4e4aa45748f7b240a3dcc73292891de62e4431d92a7199a086c73a920b25b93d3677c8e991dc2093467b9212a4174a141458e769c1336b477c8e6119da10f473e8e991dc2056c3de8ec525523dec6f38be317c2382459a8b4922863a9481d90d520563ddc7328e9d1f4a082c97492891de63d2c6dc8b91164618ec330821b205e4b5c74f920b1e9938267048c6ea5b74084709925c9c133be474c8ee125522ba47bd8e091df23a647708a9914ea4b6c7328ef30c76086c64f92971b7240bc53a8c231df23984676843d1cfa3a647708a991e4e49bc5c88ccd1cea375496286fd1bfe38fc27a8f211d3e0df41858cbb1f123bd271fc0c91da236e48178ef91cc233b421e8e7d1d323b8412692a91ef6318462d91db1cda3a7c7de8e3f228649dc84e5297a52e4a2264fcef91d323b8454c929725122e1477c8e991dc22a643de92a91ef64a848a1909d1a5e45744f68f0a9c13481470e8f731cca450c9448ef3172218ec10d8e091b72327a704cef91d323b843de92a09f131a847c4527799f6484a6eacdb9205e3e447308ced087a39f462e8c5b031e0a2c08a8cbb1d3e3bd41fc85291fb2036445a8e731bfe3752790cf911df23a647708a99049a3984676843d1e4e4aa457485290ac610b473a913f1f7a34c46668b912512) (ReplayFast.packedGroup 6 0x2cac68a8d1323da418a972cd2f22b92f8e7008f3a99ab20a467f8e1ea5f728fc4e58f1ea5e328fc4e5929098bf37bc8ab4ead8afa07e44798eac98bb15f45c991671ebe07e475652cd83f223cc787527f9176448474a50699a721ef454c8ce113da222c8345233971634b47af4efd9e4e05ec04a928ca5d33c9c368865525194a263098fd8a4e33244954cd8f23354b7e44d8ce09ef73dec79352c99a7a4b227bdc2fb04e64a32637cc6f1e4d4bb60888ddca5ab4b5471b52bd96564af268dcb2b170a2e5c54c8695176e417c68d8d1320de047c8ae4c6f939628fc9464e4985f233ec6eb4cdda41202c48ae52c98eb241fa704ce091e4d413e28c82bd209d4abe8178db911d23bd444d8f0aa4d32eb40938e529c1311b42b0928ca3c3457477cc9ed20052f5e592828b1c4941a68ae8d1120dd2f565ea8bd720d14b5678e8e8ea4cf2e1c8e5c12d20054aee6dc8ede9c2314ec6f1526fa4de384495d8cf72396499c9318ed925aa093477c91e11c1249a40d79213255d472e7088e09169239948e585232592384459d8ef9169239948e592bb19ba38247248cf724de093490952c99dc23a6493452bb9c223be45a48e0925764b2473291e124d13be677c8e991dc209347088b491c1249bc63792c925da33dc6978f549c2338447bd92df240a39948f092a924d13e7e04a817b06d64a3a941c42d0b9639b2954cf7b25be4814732926724c63b6496a8a991c124b2470881af255e4aa470e85231f92450a96fce111c12129c19680cb255e49a47bd8e9925be3b847c88a99205e086c31d8ef3250639947e49149213938467088e0925522ba47bd8f9f1c12129c6374f9f9c3a45147cf852318dd3e7e7048ef91d323b8454c92a922863f249768c6ea5432e1469791669c2338243478c6e9c1349bc66e8f7b1c1238449508b3b1f3e305c6168c2919863e44817821b0c7649c477992891cca2c8c5c3914925d23bf49748e1125422cec7048f9f182e330c7c8902f043618ec93892890c0e262c91992ae9dfb427467b8efd24fe4b346dc8b8716463e4462e8c5f0f7a417c8018dc313ee4bc497d8f14a59b3b8474c92689dfb33dc90989ef177e2012919d2331dfa49a2919cee11d3249a277ec7bd170e2c8c8018e991e4e2a645c38f911ec627dc4f68f1522ca3bf49198cbaa5d34a847cf8b3b1c12305c6618f91205e086c31d8b4924e24a245c38cdd25d24b3493f87bd1dc23a649344f9fa5422d2459a8b3b1c22382493792a924ce498c7bd8de71f3e396c8a18ea5205639949448b23170e3b6496a87bd049a4b346dc8cd525422cd47bd8de71d4a39947048be314064b9410d863b1de52f8e9508e0916922f8c5f092af1dda4aa49508b35228640ac9448b871ef6379c7528e6524ce498c76c92d50f7a4b347048661258a2cec7c88cc3240233aa962d02f043618ec7794eed9e964b942f48ceb2121335693e8cf71bae417c90990031a4234a46e192af1b3627dc6238cd50e1610f473e8c5d18be3e4477a8cc318ca33ac80c8eed2589335681792f104360a9c31d8f0121be38e45bfcf411f153bf65918d9b1dfa370c67e905ea54338247bd92a116fe302c45492051cca47849344b7f9c122dfc9448b872552499c9318f7b19aa481470e8e65228604b476c91bd25a933569508e0916fe4a244118cd51cca47849344cd5970e335409691bd1dc23a6493451bd8f7a2c8480152a19c122dfc9448b8725522ba493392631ef64abc9508c0b240a399476c92d50f7a2a648de8e0923c2262c93451bda28a34bc8ae89ed1642400a950d2a11c124abc385843d1cfa4aa4574926724c63dec5f18be1237a38249578b7f25122e1c9548f7b25b2308c9508e09255e38445bf928914ea46d48f09268a36b399466a91b524d236e47c88b8725cd4b6696c8e65253a4a6c3de8a9922864274697915d13da2c8480151bda40a38748e38e6522863b6496a8a991f9245148de8e111cca499c9318ed925aa2a649558dd11b723824385843d1cfa19849038cc31f2240bc10d863b1de546f67a592e50bd233ac848520798c63194675806b240e4b1296ccf7b2292335484e812d12ba2c847ab5235992648d2950ce0916fe4a2493392631ef64a8460592051cca3b6496c92d4a54338245bf9289170e4aa493392631ef64a8470492af16fe4a24385843d1cfa30446118c21237a382453a8f7723c249a28ded1bd2532330c7c8902f043618ec93c9283251649a2950d2051c3a39948a18ed925aa1ef49504f7796fe399466a8f771dc23a649344f77a51204b43de8f0a9c2338249378f9f1cb63dec62e8c5f1c222cec7bb8c17185a30a46618f91205e086c31d92711de64a247329149200222a4303909d19ee4bbc6dc8115031e0a2c9348f15197648bc74c901918aa3b840c6824d1c8e4a146eb8e8f1a4234a42ee925d1c6d4bbe7088b3b1c123ddc60b8cc31f2240bc10d863b24e24a2480088a925de3b8474c9268a5df1ef45c392cca0033ddc7088b3b1c12305c6618f91205e086c31d8ef31cca45245a49271251230a46168b2b24de3dec62e8c5f255e4ba45c88db9022a0a2c78a922f2032063414490df1d5e40047c8902f043618ec7798b2b131649a474c8ee102b64bbc95e8cf0a003400484e8bdd19ee34bc2168dd71f4e20144148e1ea57b33fc414905e9eef38445958b49166a))))) (q (q (q (ReplayFast.packedGroup 6 0x325403f8224a69b3cdc70b8e5aa66f394406591e2a6974b049a593371ca22c845c38cf925a630047b285cf24ce1ecc565806521d242ac8908c23183e4d3499f8beb266e394467c85cf1642499c032912126723c8c6b8827f159642ac6d787b321d21d0485f90bb025a2e1c58a8ceb1eca330c9698db30ab24bf4699916122c63d6c80a82951b8e37045148b6522da4c7c7ec833b116a37d4701908926794cfe3c2922ea69b33e499c8f231ae20e0413f90ab188e3d949a68d33174e458a9a6d2fd23721e4c1e290891c06422c6fa934d1e520e046d78ceb1ed24b4c99f8f851b3e24747fd930f1f5212046da8f49192a08929a6c785245d4d2e79b8e171cb54d266cf8db121a5392e2168e4a995b19cc5ff8c490a7619146f1801303c638146568e3ca68f2e948b153459bae40545148b2e995b06840158c70a41f48bc90f8559241e46e299dc797267608927f3cdf51ae23fbc6b28d971d22426479490db01560ecc3f38fe7195a456a9a1cd3322c625547ad531f9b7215d498f53419fde24cc7fa533f9b5e330c6e081df1f4e3fbc7368d651cbe25e4748533d9e520e046d78cf919d6330c7b492d31eb640546e08a291b3e3ea497f8ffb1aca12047f78f491f4e32541dc8797044a48bc99dc5751b694ce669485ab20294cde59093351e6e385c72d5335825a25747ab53339a663c742d590e913de4052998cb1b1f514cbe4a385ab24c12c6e29d888f1bc62c6c009525f9a5e3f2492f8f5aa63f3f4478a52619a5e49848ae4edb9db63c6c994931f1daa478c98d832d25814cb66968b831e3a3e648d7532b9bb2009c7a853299daa4c6698c909aa63f3b6c78d8edb1daa4c7c37f91e2a64f1c8c1c0930b223640e2992cb23170e400c445932399fa34145cb90a91c3e4c047119321979e45ba78dcb351daa4c3285ecdaf1dbd4c2e39192fea62f3404980531fa63e3b5472892d31da63da498b8b212616311497e930709c23cdc70b8e5aa617478c6008d531642341458c8f65245e05bc6758cc31a722c5c5c38f692616138479b8e171cb54c2e983930b25fa1d043d98acb1eea35fc33990bd217e43ac9888f1b26061e4c1e28ecf1e46422470188e50e463fac6118cf1157a34047d490ab1b5e416c096930f1e2a36d404382251dbe2e046dc90f3062a3df2985cb2124ce3cdc70b8e5aa62f2cfc98d9202a33334248cc5279992649e2987c125050a434a908cba322c5478e8f192f8a63f4c7c7288ed519d64b4c7b28cc324224c3c98b8b21260e138479b8e171cb548467288ed5170e489c6e8921116424c1c270930ca4234bf44e18673188a383c7678c450ce635fc76a8ceb1da63da4472829d05be25bc81d89c31c1e1e4c70192111dc22a643de8c011642341469c8b871b46308c71290031b7227b4445915d20de344c5c090531b5e1e5a908cf651f56270c7078e47065636146008d5b0f2648447028d5316422e1c6d18c231c4a1ecc03290eb22464c0c791930b0b021d0c8498c9720994c2e3918ffb0e46270c7078e4706560f148648eb31c0a1e4c6ad921126160e148498c95192e425c529904ca63f3b547698f69167e4c6c901531d9c4e4be298dcde72633478c8a35317a5fa4c566229313938619cc70753119386383a987cceb1da63da43c98a7521214c367138f36a5fb385c6694ce99a0236661dc9052a6173fac6d9903926163fac81c8dc11b6229840598ccb1cbe36bc1dc8fa71fea366484b530b991229748be4edb9daa3b6c9858e171cb633a430392fca617302c97c8ddb1cb54c26362918aa6030ee485552119b720c2c1be8fa31e2a48d47538e9aa4ef226c93b52fd9daa2c8c7b28e5108c24bf4728846116464c1c5c392271ca23b5470b8e5b1da6484490191471bcd484670b8cd3188a11845c38f69167e154423d86731386484470d8793078a3ca498093031e460dd46bf8ffb19122e8484b52fda45e3b549838e1719a631145558e5b1da63da48a38de724062cfc23d867324220c6497e5307970e48344f680b1200648947cd8064a60b067477253039a4a46ba980ccfd16460d0c29b8cf52152387c1dc8bc922dd4bfe1c08e90a41b2c846968b8722ba0d0c8958f7524194bf65558c451c1e1e4c5d090969db73b549498e171cb608a4674d14721354b8e18c90d2a05b324c79d52f9a28e3342901cb191c554a4e76a92c11bce385c72d9146a5832c647604f659c4e473a969c70b087a39f47b1913b1f2233ac66191cf1cb63b5470b4ddb9daa385a7e2cda324dd49de1858f34a3d3003c8f44f89970e36e43dc8f219dea38fe44d8f34a52f161c79a4c9f95263a7a96ec891246f2ed48c9520b976e12b4233526d9bea39b2965cb6b02b641bc107916099db358c74852bf91b6454a8edcbb523d52d868778fd4a5d72e0c7a6c6ed1ee139166998b8f091e458a5b1cd37078e0934531846b1fee34746eb4bdd9a664582942cb8f016a458a977c0bf0fa205247e850019a6a201c8b1528b99ea419293cc1572533177479d4f7788da158478f5207a1de1eca8c7c4db231d4a6e79c8f3aa53b3444687906ea5cf3444088811f1c462f3c78751b59faa2dec67052d991361eb47be51bd9c263cea666cc4b1cb634846988d251a5a3d4471b8ccd1d1d48065db908497c31ecc56590eb17c2387a962cdc11cd93bb6875906297c3344c8b351ed8d2a) (q (ReplayFast.packedGroup 6 0x4b046d18b21087a39f4741863b1de6399467c902f26be2c8473e8cf9205e303c6069203167e4ddc3398b21170e311c67c8559267e0f147238e05096a4de43de824d20a638948018daf1b72226c77a8125261e3f746cf8dc11f094de65818c01169a356c6238c5923b24de42b6858126ce412a9bccd79188e3e447c98f411f454dde74f93770f0a414a9bbd02f23b23e447c988231f454d7e9208c151826480c59f936b1d3e4d7c3c29052a6bf3e447c991d911523e8a9a1c70b087a39f4741863b1db640bc7c89343198610f473e8e830c763bcc8e78e8f1b464d7a9bacf531a7234bc5c293751822305c6688ef31cca481475292c116424cd29baccc316823bcc73291b325821924590936f1bae40545149373200627b444592e5068633d45d58b7ca6e72e143a087b3217243ac8d78b2ea6e32e148f0c7bd153247829b7cb8513de19f48758f7523c14db62ac8f331dd247229b5c67308f62e1c6238f911f2640c42ac933f078a309c98792e31dea226c80187bd23ae3c5a9b4c3b919ae43f403c5367992e40fa9b2cd79188e33e46d08f910e1610f46618c11182e306460d8c6318ce37946688e5b1de639949028ea52582480c9a58b210b9e2cfc5658065215619cc8908daf267238dc71c8b7f1c0a3f3476891b9267e2f9c91792ff260235946b18ff51f7946ce8d98de6a6c702a496c53619b8237d4845902f1f2210f489f8e5f11e23ef42e58e70a6bf40bc5a0935d23b24d7c7c88f9311523e8a9afc43d1cfa471c7c88f9310463e8a9aecd33170633e46828b19162a09340ad90151bae458c78e8a29165e26cc3e291a7268e2e9c8588b7920a54d0e6238cf91b4240bc7c8843d1cfa304460b8c19183631946338de519a2396c7798e651d1e3a949028b831a66480c9608b3f26962c842e787b31596019499990e92156448471b8e3926863d6c80a8d711d3e37045148d9f16fe44fc75491dca6b73d946618e271bc94d66134887b17fe31247068e050026259c6f1834720212dfe4b38b0316fd4d460d09096a6972e1c590812d0b9e400a8e5cb871642472a76dcedb26a24d2a9abcb15146e34bc67b8b35242640545148869165e2cdc3e24c5f97fe14ec3938c5f1bc54c8e5c28d2f24c2405405889ef21d24582998c7bd049a414c6afce2507ee375a9a7cd4d23714cfe6bc933ea6a34b4c76a8e171cb6451c6f38ed324064d449608f1b1ed22cfc23d8cf7167633ac9a7813b1ca228dc6af8b8504d219cc5ff8c490a76378c0098e051c1a35cc791840124c2367c58093309abf48bc5c28a371a5e4d4c791841304d219cc6ad8bff189211ec5938b1519ee2cd479183751ae638343c983c51c0a3ca486490d300264bfc7fd8c891bc6357c3a591c922fa32546df909316da4c8c40287c5165e40529a7ced51c2e396c8a38de71da6480c9a892c11e363da459f847b164e33dc59d92d319a634cc9a78ed51c2e396c8a38de71da6480c9a892c102763c6a9a7ce51146e4cb4791841307024d3c9178cdd26022cda9aac11f1c454d4e67b8b85146e2c9c98183430f0a33d25e6c6c3216133765c181550a6e337259bcb271a0a2cdc5cb90a91c3e45bc5e68e79a33a42c29a7cbff189214ec3228de30f122c2c86592e3261e380c6da9273192a425a939cb27130e180c6d78dc325154b8e56b92e2a6a33b5478d8f69167e11ec5938e1719d62cec6618cf70d962e1c99e8cd3188a19cc9a88d211a5e34a469b8e511e46104c93987bd20a6400c44d8785241d49ce2098673188a2e1c365847b164e2cec6619273082611ec4548cf7164e2b2c59d90ab1dc23eac9a78673188a15648dc83c521a60c6474c8e78a69f1e149175273a006389444d920f06fa3b842be81891f5622a47d18e9b1d4e49cc7a88ed8a6a33b5470b8f69267a334c5c386cb164e341458a8b3f1e3633ac59d8cc319ee2e5c9a8847b184e4d3a9a8ce512642400c4f6888b25ca0d0c5be8bab19e94c863d9931f21d64c0a9a7c673188a2e1c3658b271a0a33dc5cb8b3b269e226c445920f26422c9c9918acaa643389499288051bae0fdc434905719ea43cc1ee932120c94d3e9a78b870d962c9c67b8b9720061ecc56580651c3e42ac89090151bae28a4876534f8ce631145c386cb164e2c5467b8b3516764c7c801889b241e4c9440287c5268943b66828925224a42a4876916f179a2f2468f86c30f0a40268048ba71fad4cf65c386cb164e341467b8b97267a3c740aa90e921561ecc801888b1756388a99ecd33170e1b2c5938b1519ee2cd498f9003100645844d190e9217227bc9a2531f99ee2cd43a08065217244849a2534b9daa4d2a99fd33f23713ea68ab933f864e45429a6ce1322a14cde66f8e910176460a9a5d34b181633448a38ddb1cb54d2e76d8ed31ed2478c98d9203167e4d2c99b8f691da64c6c9018b3f19f24b4c8f18c01269a3da4769931b24062cfc8f18f65267e19149178fa9170a34bc7e4834322561bb48b14fa99e6e385c72d533fa5a630047b28ceb1b464cb47918381267e2e14697887b189233e47e4895d24be0d0c9308a292256367c7d4916316361bb4917533f9e6e385c72d534da5fa368c611934d04d219cc5c2887b189233ac7b28cc31ed24b4c4ae925f265e49845148f231b3e3ea46b98b1b1c1a48bc3c983c510d2422470190d31f4e29842468db51e92) (ReplayFast.packedGroup 6 0xc34864517d9706458a800cb83200143268648f2921a63fec644917ca4e721ec5938bff189233e429d86451bc61e245858e0324e63b7c64a8daf239242ac97188051b3e3e12775cc1b18322cd421e8e7d1d0618ec7798e65182e3a946f39203167e31a46338c6518c640bc7c88f931b823bac1f78869227e3ef46d18b378c7633e459b8c1b18322cd47798e65182e3a946f39203167e379464e8c9b164e4d7c6948cad10f6319c6318c4919f235e433982691c1a1e4c7598df525fe39b42468daf207242ac6cf8805202932b67478cad1e3a3a6c0ad8f1f1db132b60d78fa2966f3d4c697935326ae2cdc4024b618e1610f473e8e830c763b6c8178f911fd2368c969937517fe3124385843d1cfa3a0c31d8cf91db640bc7c8935b1f262d847a98d2f170a32b49578b851a5e34e467c8d05163236846088c171832306c6f28cd12406396c7798b3f1cca3a947e4895d068614dc45d932f225646ac71b90b1268e3aa2957ccc3239e3bcc72d8e6523ba21ec9578ef31cca47748e78e5b16822e1467c8f911f260fbc235913f20662e146978d3919f2341458c8b15265a3374991919d165e42c499989b2a0673a3c81982690ce621ec8e78e5b170a34bc62484a71f4647641268a99202a46bc6cf8e371ae638343c983c51742434c24691c8a067490481982190ce631246b983751c1a0f142918f291f463fec74d830d255940ce71b9303153247642918fa2a55f484c957824d13de3a3c8ec90eb04d246bc71b8d731c1a38140098de3068e3e8a656c70b087a39f47418edb205e3e449ad8b611ea62e146978d3926ea18ec67c8d0516324b4c74f8cad1822305c60c8c1b18c631946338c6919a2480c7798b3f1cca3bac92f8ea4995b330c8e78ef31cb639948ee8cad1d1e4cb466e90330c8a21ec5ff8c49265a4c8c71b8d9f14520e0458d913ea067467490990b1266627ba8a0c64517fe25e458d4ee38afa2ef45dd8ee319324502896cc95212d3fa68368cc316823bcc73291b2a0db30447339204a55b470476c4ea99d1e35cc9ac5333a1d24d1a656c87b19592d869ba870b087a39f45b0813b0196471a5b0d2d326ea2ffc624870b087a39f4741863b19f23b6c8178f911f26330c6088c171832306c6318c6518d2326c64e8de519a2480c72d8ef3167e399443d8ea516c2306c60c9203167e21ec21e8e7d1d0618ec7798de5193a326c6348c6718ca318c62c8bff189233e48178f911b823bac1f78869227e3ef49af93331d1e356c6bc867304d2455c7548dfb0f260f140098b03115a06bc6fa92ff1d26378c736848d14723f9481f84fd0b024ab25b0cb6110f63bcc72d8bff18923e4421e86450a76378c3c48b0b002637fc7018e050c0632548e48ad706324b8c8dc90191b3e3a3c77a8f85170634cc99980bf13de448471b90e912f2458489f80b120d92d869178b6119f22e0c6998f5b13de43a4376916296c33a3c6bc867304d2455c6fd8793078a391c70281af1e5229e40098b031bc636e43a58ef516c202fc48e808704be3e1424590bf1e5a066c7e84b61a27e2d845bd8b71163a3fa471c9339049a3c7c76c8e9b1f453fa605f8f2922b6374459c8fe9049a122c4f7867d1e3e43bc8968ccb1b62434c6cf89791c6e21e479688a51f463f54781903296c337d46f28e5b193a326c6338c6319f22d8471c93390cfa1e1467a4b61a2b62ce467c8fe90cfa201467a93011b5e3ef44e78e6ca55f33e45c18d331bae27bc87486ed22c547769989241182a304c8ee5331981e30348eed203167d4aee339933e9fd34ce47c28e371b3e0c347fd506d810e41b29afc87b1bca396c64e8c9b18ce31946248e371c720e046b8897926be4bfc24c87810daa149c7fd8f4122b63fa41868beb1bf62ce297fcc6718c637d484b807f1cd94d7e4bc848d09023fa47fd911b08e13bae6e0887b17fe31248178f91087a39f474f86450a76378c77587891616004c4788e931c063abc89f8603111e32547f28fdb18fa47229bac70b087a39f4741863b19f22c5476d902f1f224d6c969937516762cd45938ef31986399460b8c191836318c6328c6718d23a946f392c124061b2c5c38b3f26be1c2c21e8e7d1d0618ec9ba8ef31db640bc7c88b3b1986379459a8e65182e3a946f392c1267a3a3c6228c1b1832480c59f86730d96396c64e8c9b18d2319c6328c63164e2d2467c8b151b424b4c6bc92ff1af231143398cf91b424cfc3c983c51c0a380c7498b7f1c7234a495d867d1bae40546e08d9f1452477489f52ffa45e4bfc6bc8c450ce62e1c3658b27169233e46d0902f1f2210f46e083ef08d621a489f8fbd1d5203245bf92bb1c720f748328d2922de2ee45e48bcf266240bc7c88f93206244e47958245170e3c7c76c8e9b1dc63e8c3988f431dde496c7818db9255e3bd43d68b610f654bfe9a18dd71f0a34a46cf8e371c722dfc7028fcd1da2441471792ff1ff635946b18c7d221231d456f8ff522fe3ef46df930126c94d7e7a98d2f26424dbc8018dd7202a27b444d8dc11b3e28a49728ef5227e0d0c5308fe92576443404b53658f8a2cba9a1c67d100a3dd49924ea99c0a3aa48dc8beb17ce3fa295dcb871eea33d47128daf25754dd6385843d1cfa3a0c31d8cf91a0a2c5476d902f1f224d6c9ba870b087a39f4741863b1db640bc969934326ca2d047798e652366))) (q (ReplayFast.packedGroup 6 0x2d368018b6722b94c0676c8424a667009c94852d389c249aa9bacd791c5d3b6e76d902f1f224dd49ad92d30e1610f473e93331822305c60c8c1b1bca396c741863b195a3bcc9018e65167e4c046908d7f1af635d47478f531c6e100490692c1169a056c78e4b4d8fb221ec6fd8b4d193a326c8178f911f2640c478f91391e063c747cc92cd134538c65c38f831c622dec94b4be391be2f8c035529fa53e40929c0cd2727014dee1968229238d48b63028f3aa5e32ef45dd92f0a53f3ce48ad4dbf970e40bc73e8db91e423cd474f889b10063bd48bc8379091e3a9a906d37d24194e064ff8f8ea6034ccc60d8c191db640bc7c8870b087a39f4741863b195a480c59f8ef31bca2d349ba935b1f264b4c9808c4917fe1f6443d8dfb2702056c54c892b05563d4c5c28dbf170a34b490480b11b4645726dfce8f0ce6383c62f8e050d1e48bc0098de31b721d2c77a8fa325663a6c75387ad24d14e069c08f90a6034ccc60d8c191db640bc7c88c11182e1c2c21e8e7d1d0618ec6569203167e3bcc7328de518d2318c9ba935b25a64b0459093011db640bc7c8870b087a39f49998c11182e3a0c31d8cad2582306c60c9203167e3bcc7328c6918c64dd49698c471b7e270c3398e0f0f26380c94f8da326cd4a7e8178f9114063aa26dfd3331bca3b6c8178f910e1610f473e8e830c7632b477992c11d1e4ccc76d870b087a39f4741863b26ea368c6df53019ea64df498393011d1e4d9c62289c30ce64a7c70753019f223e4c81891391936327478f92c116422e1c60d8c1924062cfc7798de51cb62d3460b8c110e1610f49838e8f188a270c3398e0f0f26391c7028ecf096a0cac4b388e5260248bc91687b3159643ac98b93031f7a38dc6aa872326f63faa916d0031c4a49dc91689ed1b720df477a853722ca3c0c6e89234a7031a3c754537fa1de49a29bec4e108c248aa9bdc6611e954d9e3de8b21170e472c7128ea51b72334476f8cfd26f336bc82953778d423eea9b2cc9316c312dc78953019f22306c60c9203167e4c049b688af1d5149de5c392769e432e1c6dc85751e4136fe8178f911822305c6f28e5b183630646569203167e2c845c38ef31cca1c2c21e8e7d1b7e1ef40ad91cb2006389478e8ea51b7238dc668872307022d826dfd02f1f22280c7544b6199fa2d8474f816f1635442656592ad1a261e148554b1b98d231946cd889b1dea0494871818d20314ab63d990e9159634148b09163041e2e8c5d390f31a2e42aa980cf91134a3aa29bac70b087a39f49ba93331d06304460b9300a36b2e1c6dc81570aea3a9c77a889b0f5a46d25dfce371c724cde8638f29266d3f4e3d38d8aa6d3450c51b8e1ca5374a6c8ad4ee3992e424a66ecdd714524052980c63b1cce47da5b0cb21170e1ef40ad90531c4a400c0fd880322f148b65908b19162e499c99290ae9d53327464d8f1f25b33e4c7d18ed91d3548765c3815515964872999cedb205e3e44385843d1cfa3a0c31d8cad26ea4d6c9698cc3087a39f4741863b1de639948ea9333087a39f4741863b1de639948ee91d5205e4b64754843d1cfa3a0c31d8ef31cca47546d1843d1cfa3a0c31d8b8716423bcc7328f911f2648b47d191d90f7a2d847128d1326013aa67548e7d1d0618ec7798e6523aa2c8466e8fbd04623e447c98fa323b23b8c689878520a53b8e7c88f931cfa3a0c31d8ef31cca47541188fa323b22c846d18b609d532c8421e8e7d1d0618ec7548f531dc62c8477991cf13863a3c6d193069dc73b8c8e78e5b1de634846898d2d1a4a4da47478e371f7a311433991570e4635548194ee3887a39f47c88f931b462c84741863b1de639945b091d9245a3e8a96cc43d1cfa3a0c31d8ef31cca47548178e9f1b464b646e089930e063ef47718d0116422e645ce8d151fa61ab40ef8cf49dc72c8473e8f911f2640c45b091391a022c845cc8b9d1e563b8c6a08fd30d5a077c67a52d99cfa3a0c31d8ef31cca47740b78b21170e473c96c87bd16c238948018d211a2636e444d90531dea36bc0928fdd096a391c7758f531a5a2efa96ccf911f2646c431d8ef31cca47740b78b21170e473c5cf8b9b206244e47758f53260e3a3c6bf8c450ce6455c3c98e47096a4db46dc81570aea4b647125333a6464b027cccb8308023c747cc915ea6470cb4114924099bb34049b450339d9e23947f54b379cbe3fb2980c3f720a548b65a08b3b245943266aa8fea9d533bcc7328eea977f3a3c62292738ce6455a96ccf031dea1d0485f92d89dd71bfc303924096c33a0c9b88f530c0e1bfc8e353759b461c2c9698edb205e3e449ad937516c22cec6618eeb1836306459a843d1cfa3a0c31d8ef31cca305c7528de724062cfc6348c6324e648bc5938e7d1d0633e45df8c6318d22cd473e8e830c763bcc7328c171d4a379c60d8c1924062cfc939887b1bca396c64e8c9b164e2ffc6248f911f263aa46908d331a523a3c71b8e390ce609a47068dfb035e0f147238e051f4629e40098b031bc6456c6dc874b16723bd48648cf9162a0ee49808371100a1f146658f8504be2cba864cfbd2192273c59b50c9a192367c7c2824d1e3e4882754ccf91bae093478f8ed91d3606bc7d14bbf9ea62e1490989ef177e2012957ceaf1dbe38f44e9936c995b379c7f48b3b166a3bcc6618e65182e3a929afcf291ff6) (q (ReplayFast.packedGroup 6 0x37d425a8e6d1dd228ac8e453b996363e448178f1aa23f3e6c890911f162a34cc9dc53e9970a34bc5cb8f5f25424c0c75b8695178a419c8d58d1ea7cf2e146978b291a0a2c549ee8e79265a337480a8f5f25ca2cbc75b811f0c6e2edc5be537798d231949bb53c1a7823c729f2c2690c8a3a3c74f93e397063d329ecd1d321fa1e6a58dcb1b205e3e44385843d1cfa3a0c31d8cad27b24f2a9f0cbb721e54f2e385843d1cfa4cc48e38cc31832306c9edd203167d4f6658d902f1f221c2c21e8e7d27324f649bd868f1d52330a9ecd399163640bc7c88f930e1610f473e93d9238e47642538fa2a7b34e6443d8c491b462c6c8178f9126b63e4c818870b087a39f4741863b1db6330c6088c9b1bca334478f8ef31cca3a948fb8cf927b240bc7c88cc3035e3aa29eccf531a7234bc5c28fc9068639e474782690ce64e5c74f8f171c7a38144b3901107763f2445d9121029e25746978f911f2640c438593d91e2e38f41e28e4727b64f2c9da53df9bc64ece0098df91c0a38f40d093b2a72f33e459493969e2f3b640d08f16a7973e4421e8125111e3bd489f80bf279539e61a1912b1e3a39e29edcd9f123a4f6a9eeccf9165219f41ea8cf4a7b744fc44790d2a7b337042b18e95123a44fa9ebc50b1ee14f566978b8b22c14f4e339826910f631245ff87151c2a382c9e387891c7a0a647a453cfa4423e8a58dd399279e2c6a9e8d1ad011d4f3e76a832d23c54f367708fa31d363b647538ee517623ab44b187ad19923cf47ea53cb810e3cb29e4cc4f1c8e38149da801317da378a9e3ce0500264f1643d8de296372c6c9945319832635cc7d44b1ba58a4e62990ce9d1fb54b1676a91e319f23b6c59480cb1ca24b141a183d519e94b167e48e271e6d39e667c8d0516320d0c29b912b268e39e29ccd399258a40bc7c8870b087a39f4741863b195a4b049e18b8719fa3b6c5959321051616bc8558acb1b463892990cb3b205e3e446618c1b18322cd4385843d1cfa3a0c31d8cad24062cfc79b8da30e1610f473e8e9f02de2e1c59d902f1f22330c6348c6718ca318c741863b1de6396c67e8edb16564c845c3870b087a39f474f816f205e3e449ad8b3b198618ec5958b1b167640bc7c8931919852c6e7a98d2d265a38dc3918381275e38948018db916354c867478673188a35fc70793b1078a25bc6ff9321159638fc71290031dea36e46cd93c4a58b3c6c9cc53c5824a4062990d3a921563ef46d789931cd94ebe67e8b2b16762b2c9d786951c3d4f0e7c8870b087a39f4741863b195a4b045c38ef31cca33f476d8b2b16922cec8fb86cb27863b6c59a8f910e1610f473e8e830c7632b49608ef31cca2d248fb8b870d962cec6618c1b1832480c59f8f3727763a3c3398c6918ce3194631935b1cb633f458a8b2b0ab24c8462286730e1610f473e8e830c763bcc73291f71db635e498f92bb276238e42748867078a25bc6948dff278a2b2c03293a9215644847de8daf258a375a9e2ce3f1c523bd2990cf531a5e4c8471290031b7227b458d8d9f24c14f0e9178bd78b5e2f5c9dfd12900c938a60928e28a63f35e499f8e0516fd4a2e67e8b2b2516389456590ab10c6387a993cd75264d4eee5c38cfd1a0a2cac5cb86cb1a664eec6998b150f664c7c8748f1ca777400c401888b22c24e469c893c1a1560552945ccfd165607c457e928aa7334e648178f910e1610f473e8e830c7632b496093c1168240bc385843d1cfa3a0c31d8ef31cca3a948e393bb213647649df53c1a73240bc7c8870b087a39f4741863b1db6330c6088cd11de6399475293c1205e3e44661870b087a39f4741863b195a4b049ad93c3205e3e44385843d1cfa3a0c31d8cad25823b6c594935b0f662b2c87593c51f22330c7c88a031d514f167a9939f1a260f5485553c3a7423d4c5018ea8a78340bc7c88cc31822334431d8ef31cca3a948fb902f1f2218ec65692c119f22ca49a58acb07aa42aa9dfcf911f264ef653a8fa2a77740bc8ec8b411b461c2c21e8edb16522e1c67c8f911cfa3a0c58a935b1f263e8c1ea90ab0a6e20143e288231ea634bc70cd30326894ee678e9344a633280c754530b8e4635ec8178fbd1aaa39f474f816f13263fac0c183731bea446c7f68d651c724c2a9cccf691da64e6490193191daa33ac9608b3f1db64e947288f6519864e9c97e8d7f138619cc62291571d9e23949d5922f277216bc59487b3159643ac8558d13273e38629dcd3a11e6e385c72d53b79c8e4ed625a8fdb1dd24ece0159044a7633b3c7a78e2f0056445a9d7c7410f6643ac7af8f0ea75b31148ab4f4d8b5e2ca45da8f4c96cf2d9c98653ab970e478c6a993ab27423cdc70b8e5aa75736cc3d98acb21d64ea46788feb1b461c8c9818f22a7532ca40078d0121554e9e9cd8f371c2e396a71fcb87022a38fa9d2c6ff23c54e8e3c98ee327294e8627091caa73f2e1c4ae939d89c245729cdcd2d170e2574270915d1e7e472a9ccced526354c6676a9319271a4b049cc8e5b1daa385a9cccedb271e3cda9cbc5af19e94e56702904ca7273b5470b5391970e389480183ad100641cc7cd9160a71f2ca467c934b15960f54855538d9daa4c6a9c5d12920e54e163de8b2b27094e268bf8ffaa70f1ef467e8b2b0d962e1c8299385a0be24547125383964a0a2c5ad5297976e41ba7ccce731e25) (ReplayFast.packedGroup 6 0x385c72d4fa7967e480c6f38e27228d489633992c4a7232ca45c390031116200c6828d2d272248929d7ccfd16522b2c9d793a9215634846968fa70b5e334c6aa922f19e2270c3398c4520663ea29ddced51c2e396c8a38c0b27da426c76a8e171db64eec6698f65170e33f45eb922f0ab219cc23d935b165230546138c2d243e309c7b28c450ce633f423d935b1652483c71f8acb07aa42aa90fce511a5e4ebc71f8e251e2a487c6dc92d9a1c61de40c68b3320312f5e5948bd6a3933ac476d53eda28e4be4365909aa6f7302c94592f91bb6396a58dcbb71792119a9e5c25f1fa13aa65948ea8a7132fc49c453b9976a41ba707cb8526054a6609282850aea40629efc53b27bd2d9e5b392991afe383c9dc870b087a39f4741863b195a4f2c3ec935b1daa40bc58d8a991b460aac347937b1ea6330c5c293031936379472d8e370e46064c7ae8ecf11ca4fb476d870b087a39f49dc935b1daa2c6c5b38e0f2532368c347832d26f63a0c1558f530c7632b49e58cc315322e149818de51cb638dc0c98f5d0f2638141e28e471d62472474f85af0fb21c8c43d90d31b62004c1958b29205e4af468d895d255645746988dd11936313c7c98edb0e1610f496c8fa325664a3c74d92f5108e131c6dc920b1bb2377497788f31dea18a475352f59bc631049f58f3b25e94fb67de8d551fd6051496c9333a51e34c48b38f5f26654fae56f89f3212d4726385843d1cfa3a0c31d8cad27962a645c293031986379472d8e3703263d741e2872327121e4a94ccb6727721c2c21e8e7d1d06383c76d8b1b26b63e4c31d8b2915321c2c21e8e7d1b460aac347832d26f63d4c6618c9b1bca3bcc747923327d2377468d8cfd20be4f3c34a8dd8a7d32e0c696895d22b9346e6688e671d49486e6418f129efb14147378fea9c1f1c2c21e8e7d1d0618ec9dc8cad25822e1c9ad8ed51db62ca458d84c70f7a3ac47078edb0e1610f473e8e830c764ee465692c116ce4d6c76a930b1635383e74f828b0b5e4e0c8e99053198633f46088cd11de63994752530b8c7632b49e5816f1b662e1c5ed8bd9205e2ca454c87bd0e1610f46d192df1dea0494142930b188a19cc9628e0f0e461e4c1e28dff1efa42446328c69203236e4712530b9b462e1c9ad863b1652056c3de870b087a39f49858da3170e4d6c31d815b0f7a304437f8cc31ea6473c7798e8f24364892985d1c71986318c6338de51cb63bcc7478f1d23d2400c71b930b100648947a94f7d9b464d6c31d8c110dfe330c7a991cf26064f1e71b8e5a96cf4ee49ad870b087a39f4741863b195a4f2c58d93c316ce330c5cd8b9f239e471c8e193e58e1610f473e8ed51db6318474f8e830c763bcc9f2902f18922ff472d863b1de6211c54c815b1b46032c7a98d2f170a4b948d780b113da066c71b93d51d1e4c649e38db9088e3df477a4e4f97622e247274b67a7721c2c21e8e7d1d0618ec65693cb1de6379458d8edb16524d6c76a93c31822318c6338e5b1cca47dc6308e9f1d622d9c747867310f631243228da31a362e147a992bb1af21e4c1e28df527d1346e6d1870b087a39f4741863b1de6379458d8edb16524ee49ad8ed5195a4f2c9e18c1118c6319c72d8e6523ee318474f8eb116ce3a3c6248c9b1f2640c46828a991a361c2c58d8edb165210f473e8e830c764ee49ad8ed5195a4f2c6318c671bca396c6088ef31cca47dc6308e9f27861914758887b16ce3a3c3398da31af2312495d83c50f2637d49f44d1b9ea634e46978fc925ca4a848d78f5f1d4a047c6e88e371bba44e4668906f2632346c5c08bb11c8e376419592d91e060eec94c4f17888e40629c4c87b0c8a4b8c5d090969f0b184c6c98feca7d343447948cf9049a10f482991ff1b5e39b49f48dc10cb2184c6948f851c6e38e46cf92e327112d9e43d864519f2056c126843d170634cc5ee905323fe36946d78da327d340546eb8cdd1b3e370489f8e6d111e37d481b53c3a6b63b54817870b087a39f4741863b195a1ef496093c327d24d6c76a902f0e1610f473e8e830c7632b49e58edb16521ef46088cc31682473c8e18c611d3e38fc77a8b870c762a643de8b67024a3bcc5c38c47274a3a3c2ac867325760f14723930f1b3e156412687bd1b4638947c28db91b824ed25b3cf530c923be497253e999a23bcc73291f726963a929d2cda326b94ee67c8902f1daa3c6c8f193b926520cb49d2530d92ba4c329d2cf91205e3c6c9c692c11daa4ee49948f651ed23b4c9018b3f1db62c6c9d28e51170e2ca43de8da327d21ef45948da325be3c5454c8b8726063c8c5b392fd03261c8c96253e9a45e3aa61458e24a733344c8ae52c582de311498783c526214b7e5c3811525bd2d9e696900316ce45729dccf91205e4e3458d93b925823c6c96253b99f2240bc76a87bd26963cdc70b8e5a96371c2c21e8e7d1d0618ec58d93b91e3640bc7c88cad27954ad66d38d2d25694ee69dc8b1b27323aa478d53e797123d32754c68f167640bc7c88ea919854ee658d870b087a39f4741863b16922cd479b939927723c6c7798e6523ee3124385843d1cfa3b6c59d8fab19863a0c31d8ef327ca40c489c8f2b19363c7c8178c6718c64d6c6568cfd166a2e5c5948d051632368c75481af07763d4c9f393e91d1e0d0c29b8673272e335474f8fbd1e2e10b471e87931c8e)))) (q (q (ReplayFast.packedGroup 6 0x4b62819d1d50c0e262c7a9903324223a3a9ecceb11db53bae77588a923aa33e49ec4d1ba7261c2c21e8e7d16ce32746618e830c762d0459d8d1b20623bcc73293e52646470a996cd2f170a34e467c8d0527ba4cb480a8cdd165e26cc85c90e9234e4d1c83b53e58e1610f473e8b6727264d6c64e8cc316763a0c31d8fe91de639948ee91cf1f262e7c5cd93e523ae129c90f50319db62d9c9c9870b087a39f464e8cc31d064d6c76a863b16822cec68d8fe9258240c48e18f931d62474c9c98b670e1610f473e8c9d19862cec741863b1fd24b0481891c31682346c9ad8ed51db63e4c98591d92779474e74f828b0b5e474c26391d9277940c6385843d1cfa2d9c64e9393198633e46d08b3b1d0618ec7f492c11682346c7798e6523ba4d6c76a902f1db62ca47c990312272473c5cf8b9b1eda4f0c5c391b123b2447c74793a716ce32749c98cc319f24d6c76a8edb10463caa9d3cf53274e192474f9373188a19cc2ac8cc71c7e38948018ef51f4636e40c78d9b1302245c78190170bba06347238e3ca23f2d047d18823223e3d4a9c9cf91205e4e349c9928b258208a47c8902f1ed23b4c5b3938d24062cfc9c9928b25823b547b28fab1db62d2c6058c9919e233e49dd8e51170a34bc70b8e5b228e4be491c92f5245e483c71391af0afa4c346ec8523279d4c365c28d39165234145db86951dda419408f8b7ca41f2e1490753bb9f2240bc9c6928b258204ec9c9528b970e3e448178f691da64e349018b3f1daa3d9476d8b2927264a2c2a893bb1ca234e49868cfd08c2385c9d792df27223aa478a8e27244a48ba986cf91205e4e4c60592f91bb6396a9ddd3930c0e4a2e9458f91205e3da4769938d24062cfc9c98c0b27764be46ed8e5aa6f735e4713528ba7263e448178edb170e302c9458f91205e3b549c98edb26f6181c678528b9ca24a2c97c8ddb1cb54a2e230928a9c4f385c6694cf199e2426a9bdcb871f2240bc6058da126f64fb46ed8e5aa7273e44817938d27264b0476a8f1b23c63b6c594832d265233e4713834307aa33d2713ced51e36478c0658e511f92389c79b53519ab61e4c7239093096a32549a88e34a75712b48f253939f2240bc76a8edb27263aec5c393ab1ca24c349cc84e11e6e385c72d53998b5e2ca475487b3159643ac9cc90aaa74f33e43248bd6a7573e449c98ebb205e3c6c76a91e31eca3b6c9d586ff26514eae5c38b19162e33e49cb8bd70b9e416a9c9cf91205e3da4769938d24062cfc78d8ed523c63b6c9c9932902de4eac7c8902f1e363b548f1939326524e9c37f8e50a7574bf46228d7f0dfe4ec472888e527554e4e76d93931cb64e3c79b4cc79b6204946638ef49f4f05ec75352d988f630546138c2d25b12d9e5b3870b087a39f4741863b1f4e40bc7c88cad27de4b0460b8cc31de6399459d8b4b274a1c2c21e8e7d1db63e9c5b38e830c7640bc7c88cad182e330c9f792c119f2148c79553a584524742795d02f1f223e4c594921f23ae0f5482953ef970e2d9c7d3902f1f221c2c21e8e7d1d0618ec65693eea6d7230c79d53d99652487c8eb83d520a54fbe60a8c1324062cfc385843d1cfa3a0c31d8c17205e3e446618ef31cca2cec8e7935b16963b6c9f78edb1d621c2c21e8e7d1d0618ec60b902f1f22330c7798e65239e2cec5948b4b27b23bcc7328b3b16964dac8178f911f263cac5a593a49e5747644548fa2a6d7181c8e853d99d1e181c8e88cf927b230546099203167e368c9b553ef9ea64fbc59d8b4b223e47448178f911f262ca44c59210a7df3a3c9f78c450ce62ef45dd902f1f223e4c8188b29162a39f467c8d2f0c922f5c74f855923c2475c8d891391e563adc9b98e3f1c4a400c77a8db9031e27b490f8f0324c2177464889cb1e76367c9878226a7df4744819c47b0aa219cc4e18c4526220f148698db11d622e7c5cd902f1f223e4c5948e7d198e3bd40928e9f051616bc8e984c723ae262c90f4cc7822a226c71f8cc7217e1d029b9cd2f00ca448466e9373202948466968d39243e475c0ad92112595447e69c8cf90c924e4488f8064a7b33a7c14585af27b14bd658a909b247234bc97a4eed9dda45727d3cb671f4e40cc5c2813b1ca140ce7d38edb16ce3b548198e171cb6451c60a8c13271a480c59f935b1f224fbc9c4813b1ca246bc75d8c610452426a9c4cfa716ce3b548198e171cb6451c7b28edb1696334c09d8e51241e08a484d51afa35e08a484d51af84d219cc54c8c4909ee34bc51b91af1e46104c98c8793078a4e2486953f18eba33029f7cfa71db62d9c76a90331c2e396c8a38c1518264e349018b3f26b64fbc76a8f6516963b6c09d8e51241e08a484d53ef99a604ec72893ef19fa3e4458a8b4b1a5e28dc9f88f651f5604ec13486731dc2312427b8523184e487c9f993cf1dca04443398dcb17624f3475e8f151b8e4c3c1e28e3ca7e73a9c2ee8e3d0f260f149c490d2a7e34bd475d53ef8452426a97ad3970c6e19f41a18e18a41f34b467e8b97165228dc73c911f2466457483380b10d2a2f7478789a2a43f3a6c7d1503396ce3b5460592f91c2e396a678ce27228d472667c90529f4f3b545b38c13182a3e9c5b39293170e3b549ad8f651db62ca48e48cf1172e33f470b93bb0aa2181c7288461275e38fc7548f15245e4e449128cd299e32d9c76a8c0b25f2) (q (ReplayFast.packedGroup 6 0x2b2c03290ed1c3d357e5908cf91abd4dce97e92c117ba39f467c8b2126962b2c8559373258233e42e7934b00ca44845908acb215639f43de8f090afa2cd45c3931f19f24ce485586511cfa346c60893311f5a4cec8968d791ab630046088c4718b234147868d0f1a6e2eac89b8e2316da3a6c76c8f5113e647f470293a3160649d2896d12d04fe19cc6088c471b5e33e468d8f0d202a3d6c66e8d9f1b821e1475d8f91227e077c89b8fbd091a355c51a8fe6a25b3c8c76a87851d3d4cee67c90ab1cfa389c76a87851d3d4c7e8f18ed50f0a3a7a9b9ce510f0a3a7a9a7cd79188e38dc71c828d16fe4404702934ea5fb4bf45ee8e7d1e6e396c9f28e7d1d0618ec79b92c1164233e46828db3170e346c9b98e7d1d0618ec79b931f1a524cec8178b1726622d246238b2119f22c6482e90c31de644843a08e8f1e424aec3c98e47096a4cc46d18dd71b824db299dce5b1daa385a98fcb1726623cdc72d8cf916324c7c8178c011692303c6238e7d1d0618ec72d8b2120ba430c7798e3722521d04747828d1b5e3c8495d8c5b0f26308c8448e03225a4cea98fced51c2d4dce9b9931f172e3c6c3658ef3205e3a3c8078d79188e12d47578e472421403e80786cb172e2c846828b8726321ef4801888b175641ba98cc6cb172e34a45908cf91a0a2e1c7868f0926322e5c6948cf90f662b2c0328e1f2242405466e90ed1bad4c6679090031136222c77a8daf175644dc83981a112e244847ec8dc11bad403e8559057159614f48018e251136222c8078bad21e54c7e741863b19a23a947798e64a4232dfc1f6933ea6e73cdc72d8ef326e63a3a97ed2c10b9e2cd45ee8e7d19f22c849a58e831596019485591211b5e4ce497e92c119f2173c9a5806522424ce473e8e830c763bcc59a8d1b188e484497c8e5b263e3a3a97ecf5325fa478c7918c4526624c6470289671b0a311460087931c0642242ac8c0f18463bec99d89a51f8e30cc6da812526a14dce623931f9c6e38e4146931ea4234d2c3de8f090ca2208c89a4c5b8632156499f81a118b52f7673e8bdd1cfa48449b98e7d168640bc74193231cfa3a0c31d8de7198e396c68d921d02b63c2459786511cfa3a0c31d8d1b166a3bcc7329205104644d2597cea51de6399290ecde7243a2cbc5b58d3319f23c745c1916325b22c646d18b351de638e471b8e65229248148158c0f181a307c61188231c422cfc6b88d331706458414a88031b4a458c6e38f1d188e33e480a8dd719ba367c5b28dc122122de485f8cf916322c546998db316d642ec5d29077233a29943b4916ca17f42fc7de82f9226a3f443288e59192612dc9969300a21333e45d39053226a3c243284b2f9d4a3bcc73253239ea64c6a908ce830c7649ec84e8da321364b04991921097bb2f7473e8b2f1bce44246f38e7d1a364e347418e9f0c7649ec7759210a2134f9472d914697bb426c9948e9f1d0633c431d8f5324f642749608bdd2136451c72d8e7d1d0618ec68d910921d21ecc6d191caa2133c7471c8e371ae244243de8da3239544265c18b21188e3c347708f090ca244dc37687851d36488488491631f4238b46df8b811d4e44d425b92fb253d2f767528ef31cc93bae59a8e1d1dd6056c7848651104644d2775cd3317061bb48b14b2f962e4b0458c933d165e34cc5c18cf916423bac79b8bdd22c6396c40191c31e6a417470b91291daa07ec74f4b2f9a662c848e1934aa6472e0c0968b2120061ecc56590e92386343c68990ab17062dac5d38bab22f2083c71151c397064ab29f2ce171d063d4a818cfe1136a3f6a908cea51de639927f3cd7109023f9c24c8ffaa5b32c64245867d100a2e945d391a119ea2de4858532d9f3e4a7a7e8d1350ca2142c65d50bf85c63dac25a833b21b637d47488d651fdd42ee6d990bb217e45b68b68db90aea3f4477a5373962e4b0499e9373243a4b02775c9a321d21ecc9a590c2a6e72c64874912b20b61ecc9608da3239548765c18d3322c6368c5908cf9243a2e9c8554cc79a662e0c8a38f371bce4b042e78b21239633e490e87b3215643a45d3916296873b545a14bd7a6363cdc2e792c096872d0c70b8e5a9687368c6998b8326363cdc9608b21239633e490e87b3215643a45d3916299872e1497293031b56330c71b4f1180ce3c42819cd751e4538665958cfd24c94b0e5db92c29edb41bc1078f8e9db72edc5e2919ea60b15f49958f5119324c12900cf511a82376499584ad24014f666a29200985314ec5ff8c291bc53fa66c9923a9fc72e4c7af8fe322cd4cde3a19336a5b735cc96d4cc39ae64cdc1e28fa8a47f349491f539390d63c7a5b3cd311ebe459c0138f0ea6b7088472f538597222ca467e846127092d365c884e116994e169c290529caf395c3294d1b9a36368c9ad8b67193a4e4c661870b087a39f4741863b1de6399459d8fe927b24b0411491d51a5e33e45c28edb16522d047b68e1907aa3b6a70cd0ab0a6e20143e28e18a6b74e4c5b3870b087a39f464e8cc316763a0c31d8fe927b24b0468d935b02763d4a9eccd1b16ce32749c98cc30e1610f473e8b3b1d0618ec7f48ef31cca47749ad8ed51db63e4c7b693d9170e399459491cf2066368c5c3902f1652473c5cf8b4316822e6c73e8cf917ae3a7c66393731cca3baa9b9cf5326e64cb471f8e251d1e3bd46dc86730ab2) (ReplayFast.packedGroup 6 0x228a9a8cea7263e36bc1ea8e6d12de443476f834722694b667c98ec5193a326c7308d1b1db24a3c69f8f0d226e44b40ad8c1718224b646e38299232648dc5b98b7b10f637ec3ec90531a2633e48b18e6b23ed4b667c98c930e2a315c64e8c9b1cc2346c76c928f1e1a44dc96c8c930e2a315c69f8bff1cc2346c7869137256644b46f28c6918c60cac3028e471c06180c9a892371f6e0c6c31d8ef31d1e23b41348e3ca5b312dc78953019f263f1c7308d1b1e1a44dc76c8c6718c6305c6088dcf1b264c042498c570e2a324c96c8c930e2a315c2498c17182225bc28281211c82437c88e8f3b24360b1446f8d8320214b667f68d691aaa48ec7cf88df25b239045b052d982324042980cf931b26322c7308d1b1e1a44dc93a92b318ce31946318ea7260235a46c08d771b063fb496c840d09fa12347498fe4a6033e4c7308d1b25663a9c6c98fc71e1a44dc3288c6518c64c046fa8c5318ce364c6318fed1aaa398468d8651226a322c7e392750e623a0460b8c1126b13a066d18f1698a7442488e89a1226a0d1c03553019f26398468d92b31d4e364c786913724ea327464d85b30a4e4c046298c4f22123a046d1868f1e2d4c067c985b30f6a398468d92b31d4e2eb46c98fc71e1a44dc93a8ed9225a056c3288c6518c64c046e38c7d13e63c647758527193a326c7424eeb96ca3bcc31d8fb70f0a464c89a8d15068e3bbc7a38da320d94c067c985270b661e4c7308d1b25663a9c6c98c8b1e1a44dc93a8c9d193638bc7f98cc109fa220474292d8a65b37946e3850b024e3edc31d8ef322db3a3c85dcc4f1c5d42fe5808e94a2133c6463e8cc096cb44b40ad8de5182e30447328e8f23ee34cc7a3503798c247da742c2ab0d1e3a0296ccbad225a4b6431d8fb70f0a049c7428d1d23253a165d6912d02b6379409391931a2a3d1c7478e851d8a44b41268de5182e30447478e6b206e3e02742cef31d163a1431d52d9a25a056c6f28e5b1de638dc7478d27165f2e3c28591629e8f2e3c8b15037a3ee2c041f78ff899173d147c98ec51f8e398468d8f0d226e49d476c92b3225a056c64e8c9b18ce318c60d8c19182e30448478b3f1a92441c3c986050b66480c4b780c9274639b47328daf1de618ec7db9351251e364c7f68d691aaa49f490d8ea71c8a39ac62789f322a2322c7f9521b8926315c38a8c9324363fca9a8cf9317fe44b46348c631a7e4c7c4488ea7246e1c5464986029f8f2e8493a8c6718c6306c60c8fc71a363984328913524ea2e849a886d50f2620346248f0d226e319c6328c1710f62b5c34792111c1a3f9c1348d7318fa31fc81b8fe51e8d3f1e6a48fbf12de0d547e35211a25a33ac60b8c11242248747db8fcb0c762ca41ea8ef320a6399467c91f6a43b1e140ad8b830dda458c68a8d13198f464c991cb7b20a52d0e8968de51a7e48dc6e3831b1fce3a3a9a8cc6718c6421c6fa8fc79b1a39b277dc1c1246d48467628c17182239ac90891f6a633456c1f69150a42344b46f28e8f1de618ec7db8c611f69403e624912d10f609a47178e050026378c5969052a3df44b454c8c9d193647ba7f3cc4904d219cc71e51ef970a4cca78bcf931db244b40ad8e5d182e3044836913f1ea648f47db8e651c8a47da89fd12d1532327464d8d2d1fc541b6762912d1532379464e8c9b182e30447478e6b247a47dc6978fe2a4eb346c8968a9924ea41b489f8e611a363c3489b8f9301ce3a0c68d8f0d193a326c6348c6518c648849598f1f153224ac836864506324a8c78b8f931cc2346c7869137256634fc32292a31b5e0b8c7da8c4910f62ed491b91ef1b8e3a9c7ed84b7096a03646fc8e731e113c5e171928f1f6a19fc43d8fdb116a3a746ff86231e2e01ac7d98dd111be393c753513f9f2618ec779864501ce398476c8f0d225a2a6472e8de518ca318c89b8319254636bc8f88fdb18922b5c25a8e9d1c8e188c71e8eef00d63a3c6d18f531ba24ad293ace611a36194489a53a39bce305c6089294a25b3e4c64e8c9b1e3e3b6299dcc830ca54c7e5d68d3f23dd47c67c992b3193a326c6e3867f10164a3c7538d3f175a464a727c9631c9d41b67a280e718ca318c60d8c19182e30448478b3f0f6a480c777806b1bce368c3478dd124fa4a8477f923d20da39948f84f099bc6310478952a398ce318c9518e6ca69f32448124f658f223302924cc4724913a6e8818ed11cbe39b28f1cde727ca396c8a34ec19f5a3a643284e57989a35e472b915a967b2cd459e914725f2379c0658ec0a67333e499c4f1b9e363b548f152639ed23b4c59f92031daa4c6a7c9cf9324c6346c74d8f0c9f57305c7a28c1123e53e465748f459d8a3d127c9cf931f2240bc7d591cda39a3d925bfcc951802303c8448e030f2e089434f8db4a5fb32cc71d5373a6e64bf45ee8e7d1e6e396c9f28e7d25822dfc58b8b191e6e396c5a48e7d164233e482e8e1722523b543c28e9e96ff43b46238e7d1d0618ec79b8e5b164233e468d8f0d1c2e3bcc71b8e391daa3a3c6b8828d16fe3a7c9a78e051f9a46e492e8be71ff631f43c290531e1244da876cd291d0618ec79b8e5b164233e46828b871c2e3bcc76a8e651d3e3a946688b970d964d0c6eb88691abe42ac82b8cf515960f74832900322de222c5e790f29abf33e469486cb2686375c66e9015172e2c845c38d5f0f66))) (q (q (ReplayFast.packedGroup 6 0x24ac5d68f82a4eb398468d8651226a3e4c64e8c9b1db225cc94792751e2f306c6fd8e6527462c6460c8e2b167e403c60b8c110a520cdc6d181af1e2e36049ac52759f26398468d81271b96403c76c912d0ca233ac64e8c9b24ea4a3c89a85290f4e3f2c74f91e91d41484693a935d8a524a3a6fdcf931cc23bcc31d8e831bf63a8468d92b326ba3a9c8078ed9225a194464e8c9b265a3edc0ef931f251e14a489a532d9a8e2eb449091ef824e464a6fdcf931cc2346c959935d1d4e3bcc31d900f1db244b43288c9d193644d43d3842d251e3cbc7db53018eb24c02797c785263d4d767308d1b0ca24d744209134a6bb346c730865126ba44d25a1ce6116854d767c98ef30c763a0c8078ed9225a4d746498c571cc23bcc31d8e83201e346c7868f2f11be1e9c7508dfb19262ffc8968c6918c6380c8f486029bf718145a18f3a9e5f3e4c7978ed8a6bb3ed479787a723d23a8294bcc9d19364a3c6989297033a37749955297970a34e48968a99193a326c664915f1bba047c94b8dd89687124c89b4f2f9b4606bc797500f9f26398468d8ed90ca231a46328c63201e2d0c89a884126ba3bcc31d8fb517fe324c3018e030f6a01ac7778da311be3cba9aecf93201e346c7308651226a21045a18c571db23c3472e8c1b183239949d18b191c562cfc43d935d04d237ec6d181af1f6a3d4c8f7932d226d4d7660d8e6527462c6460c8e2b167e403c68d8e610ca244d44208c571e1a44b40ad8de5182e30447478b8326ba1f6432291f71a66458c89b8ba724224cb496c535da01e346c7308651226a306c9d18b19183238ac59f935d1a36398432881af22694d765a1887b225a2a6472e8c17182237ec6d1868f1f6a47dc7a993e926b93cbe8f7923c9687403c7308d1b0ca22d0c420913496872d0c68d8e610ca244d26f8c64510f63f6c6f88de29687398468d8f0d226e403c62b8c1b18322d0c4058f2f1f26403c62b8b43035e368c7308d1b1e1a44dc4058c9d19363b64996928f176a3f1c8968de51cb6306c60c8c4123de4f9491e8ea11cca2c1c8f593a306362c647158e8f167e1c9c9e48fe69e5f3cbc7308d1b1e1a44dc25b900e9e5f3c4c195898921c23abc7974b439f26398468d8c9d19363b648078c571e1a44dc996928f1a7e2ed47e3912d19d6379460d8c1916863e4c5da8ed9225a327464d8c6518c63a0c7db8ea1143247ac6e3889124364a3a5a1c63b1de639949d18b191c562cfc7d89193096e21ec5a18dc70636391c7028e8f0656004c1348f08a65b319463184932437237c0358623048a390473f902119062da27a3cea11d3d2f8e6478c6518c6162c5f14ee79afe454a7f2cc611d3d403e8078e611a3619447f2834722693f967c98fe51cc2346c786913725663a9c5d68ba1201e3b9c7e38ed9225a2a640ad8de51cb633ac64e8c9b18d2318c60d8c19182e30447a38f9325663a9c5d68fc7225a3a8490d8f931fca403c5ff8ee725663a9c6f28c1b1832142c0938fb70c763bcc7328e8f2746313c6c08b191c562cfc99682691c0a004c43d8de2a437077c8f54f479d063a7c31d81271de639949d18b191c562cfc7d891931a2a3d1c7478c4f13e6360471787931b46421c7018fe31b164f9476f82ab206d3f967c98ec51cc2346c786913725663a9c5d6900f1dce3f1c8968c1b183214ec33f8fe51f26398468d8f0d226e403c29d8ee70cfe486c31192b31d4e2eb47e38ed9225a379472d8c6518c6191418c8fdb096a391c7a78c531dde368c347906d227e142c9f28ea103be47aa629ce611a36194489a4fe5a11e2cfc8838793240603249d18e651de618ec7418ea11a8e3f948c9850b1cd6313c6c0872722a53f966348c631b5e2c1c76f4f4f9b023d3a90dcc1b18323a746a48f2f8c8a490e18c8fdaa01f3e4c7738e611a364acc7538fc71db23c3489686511bca396c72e8c49175a44dc89a900f25e606bc7a993e51f6a490c7508db30cfe2c1c8f5850b1e5d403e7c98f451a36398432891351e1a44dc77392b31d4e3f1c8968a99182e30448078da3035e1a3c90d8ef3247a18ec95092ab1d063ed48a18ea1257a333a90dc67f174244b46f28e931d1e360490d500f9f26398468d8f0d226e3b9c9598ea71f8e44b46f292430c763bcc749900f13e63a3a807cf931a363984786913725663a9c5d68b8918923b9c7e3912d125633ac8178de518d2319460d8c191cca3a3c9d18d81248a2c6471583c5167e37fc43d8fb1201e049c72a8f8323d637244808db91f763ae2807cf9317123f1c76c912d125633ac64e8c9b1f963a7c75092c31a0237646ee84351faa36e48075243975a44b47418fb51f6e3a8450c92429d272eb45c4892b02b6142c72a829522f1486e6248de5183630647328e8f274649143938b191c561e4c7238b3f210e12d418c8d891fc13cbe7c98ee725663a9c76c8e5d1bca31946318dd1035e4bcc7a9923d1f6e3a3c07387271b0201ac7979152a5e7327464d92f29dcf3e4c76c8c9d19364a3c93acf9325663a9c5c48ed9225a24ac64e8c9b1a0e2eb498f897324ea2e24896892b1a761d6472a8315163a41ba93acdd91bba322e33d9351886a3952980cdd90cf637727e3cf931cc2346c76c92b3225a194464e8c9b18d2319c6318fc726024a3c9a8930119163f1c5ff927518d2319c631871519264b646d78e6d1dce) (ReplayFast.packedGroup 6 0x48488e8cc122121d746384f09a01e4b04590912d0dda4844689878520a5409e9d18e651de618ec8138f451f264e8c7328ef30c764acc896815b182e30447848ef30c762e0c7cc4f09a4fa2e0c7848ea70a16314c8368d831a363c3473093f102de44dc33f8ce906324c82836cf811a4e458a813d0271f6d4c86990879098a739847418d1b225a24ac3288db9175a394c89a8ad30f5a3eca784ce611a3619447848a9322693c266258d1b1e1a2d0c7309137248612dc8104b659b22323c91d52439836306419589892486438285ec1571926360c60d8c191e7648ec195860513123644870909724873abc0b792429f333e4c6998e611a364acc786912d02b631a46319163226e371c2858ba71d4e3d1c5968b291f6a312c25b8c9302ae3e6430153f19836306484785b3206a33a46388d9127e133a6440867f16d137ee7c98ed9193a326c6fd928f19d242f47a28d13182e30446998b651cca3bcc31d8f0924fa1c0c8138fb69e133a0c807912d25822c8482981df1d42184c3c28fb696cb403c68d912d19d6305c60893a316ca47dc960814516423ec482950bd9f263b146748d13193a326c76c8dfb251e37947478e6b1de618ec9d1900f25822c847308e831a3644b43289053217a346c730865107723edc2949134a17b3a843d39134a04f48748964ce999d2409c896815b1706458a813cec51bca3a3c7358ef3204e18ea908d12d02b64b045c6916299d33b148078ce91f26327464d8e611a363b646fd928f0ca244d4294900f0dda3edc31d8ef31cca4e8c90892c099d339ac9d192c1242337949088b21225a2e345d38ba320a6345c96552119d1e3bcc813863aa06f40dc7db4dfb9d8a37048078d1b1cc2194460b8c111bf63bcc31d92111a6a34dc73591f727464b046749134a4233b146e08dfb1de618ec9088f931b8242f476c52119cd6409a90dcd35225a056c18d9162a04f403c9d192c11b82346c896824d1cc2194460b8c11226a33a48fb8cf924ea375a674cb211d0644b445782311f6e33a47505275a25a1ef460b8c110d964d2c9154fc7970e2c8489687bd1c493c5e741912d1e2e44b460b8c1118c247a48fb82311d413c5e7db842d25023a826fdcf931db2379485e8e8ea01f3e4c76c8de5193a326c8078dc11bf63c5c9478fc71f26398468d92b324ea3a9c60d8dfb1cca4e8c58c8c191c562cfc78682692792409c260921b0f26391c702832b002648447308c6b226d48469089096a4373e4c7308d1b256649d475393c9183637ec73293a3163230647158fe7167d3f1e74790bd9a6a44b41e38c9d193634fc18d8ff71ede2f446ee8dd9178e48565c18d0ea04f398468d8f0d204e31ac89b50279f26306c6fd8e6527462c6460c8e2b167e398468d92b324ea3a9c62b93c904d2409c7738793212e194470280131c8e0cac908884122694f267868299226d409e7c98c1b1bf639949d18b19183238ac6088e61182e47dc67c8c9d1936346c76c8f17251e34dc59f8269256649d4753900f1b823c34896824d10f63f9c3399137078a3b3c7238e05074e0cac00992d91b46210474a90271b3e12348694b659cc2194429491349e2f3e4c68d92b324ea3a9c6fd8de51e2e2d949e48f931a36403c6fd8e61256649d47538f1716ca2dc45b98f0d226e124c5d08c57183639949d18b19183238ac59f8ed919d609a46c088ed242a38f47678e471c0a002c3c8832b002642f489687852326347482950bd9f6e42f41ea92110e2a3f2a85ec63b16e6124c62b912d0e2e379472d8e5d2326343468a8d23170a23342a28f5306d6456c65b8e391b9a3e529e4cb831d1d3c5e7c98e611a363c3489b92b324ea3a9c60d8dfb1cca4e8c58c8c191c562cfc6f28f1727921bb485e8e8ea7933e4c78b8ba71cc2346c95992751d4e3c3489b849318ae37ec732900f18d2318c9e48bff19263f1c30184b71f314f265d38d1b1bf639948078fc71cc2346c807865119d63f2c29491349f333e6440d4fc7a25a39843288c1718222ca47a391f7066e44d27a3ccf920a542f643d849304d247d47238e050656004c96c4f179f26398468d92b324ea3a9c328884122692d967308f0d226e124c62b8c1b1cca4e8c58c8c191c562cfc3288de516ca44b40ad91631a1e344c5bd8bab20a52d9674782691b0223b48ab8e471c0a0cac0099211108244d2908c87b25b3315c6f18c4116c148561348c5711da36048ab8e47065612d476781190f26421c2498dcf098214a430987030632485462b8c1718221c546498f3b1f3e4042687cd0502b6458c8bc8d151a1e083c8c98b1d20dd49d67c98dfb1cc2346c76c912d0ca2379464e8c9b24ea4b647479211251e2d9489a5211971e056c69a916296cb4b6493a8dfb201e0cdc5b252d99f264b6468d8e610ca244d46e5900f1db233ac64e8c9b24223e4c96c8d1b1cc2194489a900f1db244b46758c9d19364cb4797928f0f4e3c5c750913aa42348447c98c1b1bf639949d18b19183238ac59f92d910f6346c7308651226a09a46278ed9225a327464d8c6918c62ffc1a38f171bc64a3c585931f1c0642f2908d2111f954b667c98d1b1cc2194489a9275201e3b64896892b17622e2496c8e530ff22ec48968ceb193a326c1ea931f23d64a3c29487a71e8d4b667c98bb11db244b464e8c9b086a37741ea8dd91a86464a9accb89225a)) (q (ReplayFast.packedGroup 6 0x306460d86231a923a743da921b1e663ba484b529998d2319460d8c191f4a4a646a4525396423a0c89687bd134a23a47db92771f654ede6d18f93276e4acc9298ea71d062fcc7e38db9170e2c8489687bd18d2318c60b8c1126ce400c37e8d9b13ee37fc9bb8fb297e739845f98d1b0ca23c5c89a4bf39f26398468d921b2566494c75393c918a2306c9d18b19183238ac59f912d182e30445f98d1b1cc2194489a8f931c8e0cac3c98e611a364acc9298ea7276e324c90d93c918a23a0c89688c31e2647a475084b725fd2fce7178bf31afe156481b4bf39f264edc7308d1b24364acc9298ea72792314460d93a3163230647158b21167e3a0c8968c1718223b9c71e91f717e631848e492811f6e36bc750815725454ede7c98e611a36486c95992531d4e4f246288c1b27462c6460c8e2b16422cfc741912d0f7a19447da8673170e368c7e38ea925be36e47db8fb3226a15640928f17276e38f2929d25318364e8c58c8c191c562cfc741921b18d231946318da31dde36e41be818f01523edc7d98559188a19cc94c818d0fee0a247238e03255d3bbe5ca8b21225a1ef471252539f6a063c6d18fc69cdb305c60885cf0d9648aa90dcec51f26403c68d92b31bca486c7478e6b1de64e8c31d92c11d0639b47538b9524a63bbc7c98ec524a6403c90d8e6b27464b047308d1b256639b47538b211bca3a3c779863b1d0644b43de8651182e30447168ea519a238647da913524ee23a47d94eef9f6e36e4590912d0f7a39843288f35226a2b4c44d8fb2a4a73b147c992b31cda3a9c90d8e6b2746403c9608b211bca3a3c779863b225a1ef460b8c1124a63b147c98c9d1936346c76c8eef251e379490d8e8f1de618ec7418e6b2746403c9608dfb23e1494e7db92531c5a414c7528cfd19a147c67c98c1b27462c6460c8e2b16424fc459f8e611db23c346338c63226e19fc8f88daf03be3dac750926d067547c6590912d20a647c46fb93209cdb3b1490d8e6b2746403c9608b871d8a39b490d8e6b274639846f28e8f1de618ec80792c11a36194494b8ec51f2639b468d8f0d193a326c7308ed91dde4a3c6f2921b1d1e3bcc31d8e831686306c73593a316323064715900f25822c8459f8dfb225a1ef43288c1718224fc48139275225a1fdc1448df51d5e4c849bc8f6aa4eb49d47308c6918ca049480e80db226d49d67d9811513ee3ed489a9003189649d446f90bd23ed4a5e7db9253252e44d2736cec5243639ac9d1900f258236e48138ec5243639ac9d1900f170e4b02813cb21225a1ef46d18e24a5932ebc9645253a43637947478ef30c763a0c6fd8c6918ce318c6d785af07723ed475092531dbd4a5e590912d15321ef460b8c112392414c8fb8d1319fa33447528b4d140648f2777cec51f26306c90d8e6b27462c6460c8e2b201e4b045908b3f1cc237947478ef30c763a0c6fd8d1b25663c348968a990f7a19446348c6518c6305c60891371dde3e4c7628e611a36373c90d8e6b2746341480792c1164237947478ef30c763b648968651182e304494b8e611a36194481389a52269409e7c98ec51cc2346c7869137243639ac9d18de51d1e3bcc31d8e83201e4b046fd8ed918ce318c81380c91d5e3b448f88daf03be39b2813cec51f26398468d921b1cd64e8c6e7900f25822c846f28e8f1db244b454c8651193a326c60b8c11204e47248fb913514062dca94bcfb5252e0f5491e91c923ee280c89a4eef9f6e3cbc3c28ea720a612dc93b8d1319fa3ecc89a8cd10f7202cc80e8ea51f4a2d343118eef247947c660d93a3163230647158b3f06322c848968c17182247c48e48fdb02de47da5b9d23d1b46490e5c89332a04f31a46318daf07aa3b7a90dcf931db2327464d921b1bf644b490a9026a4374a3c5c1921a96e309fc8ad52119a7e0c6c1ea91929cdb39b47505215974e2eac90a5027a01e398468d8f0d225a409c6e3921127463994779863b243a44dc33f8fb6a04f409c9218b709efb360c6338c631aaa3df47c24b719f26403c7308d1b256619445b8850b1d4e237c89a4b719e8a44b40ad8c171822484493e8d3316e23d1a921d00f225a056c9218f93204e398468d92b30ca2142c75388df2269490e90e921127463994779863b1f6e490c68a8b7102b6414c68e8d1323262dcc8b14b7196e2458a9c0cb832701490e7c98e611a363c3489b92b3225a48dc8c99243175a3a9a908d12d2582484459092cea4873ed462584b71926055c9218f12a04f403c896902725822e34590906d174e414c68b8d1317464b2a836d06d204e3c2480792c116422e3460d8b19183238ac59f8e611a3644b40ad86511cba48448bc8d131a4e34b46d290531b5e077c89f8d831a363c346f28e5b02de3a046338c631f313a067508e8327ca18ec71b87231d02001c86d8e6f1fd6358c13f8e909d0339846749136a27f3edc7a98a0322694c866338c631a0634047f68ea0a7e344b46c98ea11a02077c829506da04e41b480792c1164244b469991c9174e4842836cf09201e4b04590912d18ce318c60b8c1123ee3994779863b1d063edc8368b21225a4fc46898ba720a54fc67a28dc71822305c8fb8e65164244b454c87bd18ce318c5d390531a0633f46808ccf1d42450c6c98f85169a048491e911d1afa3302836d2111a42344c8298daf03be3a847cccd931cda) (ReplayFast.packedGroup 6 0x18ec7798e6527462c6460c8e2b167e403c9608e611a364acc3288ceb18d231949e48ea706fa02a474f91351f6619cc1429311078a3b3c6ff800b1f76219c7a04fab9b464d9c31d8ef31cca4e8c8078fc72581490e3399311078a37fc921937724ca368c7e35265a4ca04541858fcaa4cb3ecc74f828b2275490e7c9900f26ce18ec7798e6527464b045c393f1256644b43de8ceb1d4e368c7e38f43031e3f2a9e4d21b1af2313468d8e610ca24f249218c9313123cec55c9134a7e3486c6268c1b26ce18ec7798e6527462c6460c8e2b167e398468d8f0d27e249943398c5b226d49966dc93670c763bcc73293a3201e4b046d18fc6a7e339849b3863b1de639949d1900f25822c8468d912d0ca2305c6088daf239247dc5019134a6ef0a149bb4c6798ce318c6aa8d93028a3fb29b3cf9326ce2ca476c912d193a326c9f8928f24ca398468d8e83225a4d9c8f48ea10ca23eac21691349f573e4c7a2921b18363eac60c900f17e62c647108b3f0ab2327464d8ed927e24a3c741912d26ce2ca496093a31cca39f438b8c171822342c1ea93669a17414c6818d0b1a2633e467e927d1c3a35fc8a18e8b243631149d84e8b91ca3fac6cf8723154e3e04745881d1f2d49967db85af24ca347496e4f9790f23e5a9f8cf451d0644b49b3900f17e647a47508b2918363eac60c8b191c422cfc960921b182e30449f890e71e8a36045948d5b225a319c6318c19182e3044630926524fa340c68589c3028a39bc7f650e79f6e439c4ab86130ab236046338c631aaa3df47c28bef186a25ba873d27d19f20f548294c359d9e4552737c96f0a0a3b3c7378feb17de1c8c98891a5186a439a9b3cf931cc23a0c68d8ed9256644b43288c9d19364d9c7db93691d4e44d49ae928f276e37447f187a7265a3a829dbcf93201e2fcc60d8fab18322c647108b3f26ce3edc95993691d4e1e149db81271d064d6443f8fb3050a3e4c68d8e61024e4d646dc921b193a326c76c935d251e36046228f0d225a03b46348c65197e36c480c818d0fee44dc72393eb24894ede7c98c9d1936398468d8ed9201e2fcc9b38fb725664da4753935d251e194489a8b8925824e8c7328dc11fc63744398923d276e3e4c90d8c9d1936398468d8ed9201e2fcc9b38fb725664da4753935d251e36040938b89188a306c7d58c191632388459f8e831e1a44b44958c6918ca4d646dc887f07ee3ecc829828516f639546e48fbb226e06344f98e4724894ede7a2912d1532305c6088d1319fa457c70e895d22853f8e7c98c9d19363b649b38fb725664da4753935d251e486c6c08e611a36049c6228f0d225a44dc5d68785232627cc9228d231ecb3b3c7b2535d9e5e44b29b4cf931e8a39849b38fb718363eac60c900f17e62c647108b3f243619cc62292c12746399468d8ed9225a2a641268c9d1936305c60893c926d239847da8c931a36486c9e48c451e1a1944723832b226a230c78984b7226d4da6717931123fa34846bc927d251e48f467c846b1f924da46eb53679f26306c7d58c19201e2fcc58c8e21167e486c3398c451cc23ed468d92b31e1a15649b38c1b1f5630648078bf31632388459f921b0ce631147308fb525824e8c7328d1b0ca2368c9ae8f9324363b648968a99193a326c6908d791fc648f29aecfa90f26391c25a91351f26380c90d8ed9225a327464d8c6918c6269476f8daf0d6e425c98f935d1dd14d9e75393c91c7a391c195936697e7398468d865117e644d29b3cc931cc2055c78984b7226d4bce649901e97e72e1c7c98da3256644b43de8bf31d4e2c84979818f1c494bce7c9921b1832306c9799107225a1ef46d192b317e63a9c7a18fb70ab238149b393b71cca31946318fb524a64a64799806a9e872c841be8e24a5333e4c90d8c451db244b454c8c9d19364aec294933324794bce7c992b317e63a9c9b38ed9225a327464d8c6918ca318c064824525e63edc94c8f9325e63edc12292b317e63a9c9b38da31d063b6489687bd193a326c6328c63031e3d0c0358529251e25cc7c98ed9193a326c6328c6326b24c04947852918a601aa94ccfb5134a01ac76f85291b5e4c7c9474f43964a2b4c96f8fb2a5e73e4c1448b0325662fcc7538da3276e399490d8ed9225a1ef4093837d26b24bcc91e8c4d1af23d047a19299164a389294ccdc91d0631a46328fb509d21eb47d988e91f753d0e093837d225a24ac3de8e5316f63892980cc9d19364c025f9cf9326ce368c9db8e652436398468d8ed9225a2a6464e8c9b18a24f245f98e611a36486c9e48c5126ce368c6bc9243160626247a08f4325323edc549886720413d0e7a18fb497e748f49998d81248609144c48bf318ca318c549852900d52fce7db92991f6a4dae649936aa5330a2c89687bd164a3892921ce611a36486c9e48c51183630647028e2f220d4d9e7c98da3276e399476c912d1532327464d93671572237c921923ca6cf3e4c6e892b31d4e4d9c7c992b31d4e2e546e88da3276e399476c912d1532327464d929912e64a3c398923d1a723f8c8b28d11022237746ec8baf17e54a667c992b31d4e2e546e88da3276e39947418ed9225a24ac54c8c9d19364d640c780a91f6a3ecc94c83331b36327464d8dcf08063b1a6cdd28f0e6248f48b2819b175a39529b3cfb7024e0df49ac4bf3a25a047c590906e9e67)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a0c2f3849316d2402c3c88e9f1c824e348608e2b187240828cec15b1db22d7c5ac857d1bb2475c58c8b171a5a2e2c5b58f9b117644ac0aa8d3922be48fc4ae919d20b633f48588bcb1f39430673e8ebb0f72230c4208ef5218244f2805ca9319614b360ad8b5f16b215f476c8dd91d5a4b3264dc15b23ae2d7c76c8b590afa376458c8b1722563e6c9668bc9193649bc0ad8b5f16b215f47708ed91bb23a64966932b0926475c8da843d1cfa3a0c31d8ef31cca452464e8f9b11762d2c9cd8fc923ee4ca484e93311d3e4b0418c852915262ff46f84c9ba0b633f45938da320cd4b365d98b19162e34b45b5815b23ae3e725accc991dca3b625afcd2d17163e6c45d8da31ebd430671f92c0993b2c6458b815b23ae44ac0aa8c9d1a5a2e2c89580551f36019445d89a3218242dc0ad91d702aa4e847e48b5f12ba4fa48af8b59259a326c3c286ed1e9a402c9998b7b233e351c6a18cf31d1a401a999d12b00aa268c86090b702b6475c0aa931725d633cc8038bb31d19327682d8cfd164e1e148554e8d912a3a345e88f0ea01743e421b8f9b118e3d9c65f850d2015326e8eb8027033a3c3a962c80b0ab223b4628927919d7384c71e52b397322e7c2ad4fc79f8a4a465dd8bbd2521318e25b8ad7221531a65c6831b1a6a458a9e2c64527893796648817b18aa3cea90dcd8f0f2232446c3880b198232dc3818c831102452c8119041044e301c8d15221a4de35a46018e2f211d3c3678692211cea47048da4cff905233fc782528985c64a22736c37901b6408a65dcb69198213f46b48b369c3b2cec5a08e1c9b77311c25b9099192205ec80f4b339e3a38da8d5cad7063244627cecb851b5a3e7275ecdad1b963af29d5cbbb2755316e4768c4d18b539e65c18d331cf13f066d08dbd1f8147965dd91e49d7f36746e58ebe99cb2e246e58ce4a46b312c1bc9234a60f2c8498352dd9a7e070496e52bf9afe313c95f51a59a1246928c2cd0923092cc659891aaa3432cc48d05199980e46625fdcbfb166536d65fd8db4973b2e746dd4cf3973a33ca89bcf0d197644da74ccf0d1d3244da9f8ccbb0ca12d9674c8650a6bf35dc9af4ccd9de633326f8cc491be147865c291e0a5972e0c9654ec99b4e3b22958c7e325614b6e62292daa53f315494f5069972241a29b2cc4b26c9317e6278c5ea65f080c99752eb8f0a4baa70acc511c293d0e5ca8f42a607192498152bb988a4aea71fcb251c7d4b7e59292dea4f3314493c51ed976e47b295bc461256d491662292449c1b313c706523f970a48fa9ecc4ad27b14cfe626933ea3932c848e44cd596563352938c7e324e148265c59208a37331348dc4cb1a4de1c0c4358cb11872323c15e90210c0a262484b8e7f1cb932c69378d830e0621ac7158cb11e92312c5b24e5d8bce2da2658c86b044e071c8118cb116d138ae4358a830bce408c7218b6899db33b47f55295a52a379a748cc05180e3a4260ccfad0ca2378474c4c1ba7464be47798e8ea7472cd47798e8f1e6d3c367868d1b9a3649be6d1926e985f30bc329500f8bba3b9a896cb031cfe3302762cd31033a332292ecc451ae6497284fcd3122bd36de6db8e349dcf2aac77353b99a0e4ee28f9ca311bb940b60ab902c9d83457c0588f8e9c3b450c70e528d9e4e21ac3f1928ca4232ed490852b19b1e324491d4f9d9f3622ec0aa8d391f3a4d548af4fc59f8a4ac476051b59f8a3b029cacfc527293e4e8da8f929e8b3d148f9524d9f8a493293ecf4524f93a267e2870b1d12493c89a4ea79d4e3e4a8ebd1d71f253e467c8909e983b3f1460e503b9f8a40ea86acfc521a9450e7a291429cd73b1473550499f8a4122826cfc52099412e7e2904aa1b33f1486c50999f8a426281ecfc520793dce7c88f72a1233f148484fad9f8a3eb28a2cf9122893b6676c8f929b6f3f146db4c179f8a15ba9b3cd2d1716458a608c5af08cd3e9e7c98ee11f4e3c7a7cfcf931db23e7c75392e91ce94a1669a92849f8b3f1460851db960e476a608cc1126ce18ec7798e65182e44b480793a32582306c58c8c191c5639749f88f5326fa39b498191f717222c8459f921b0f7a379472d8c6918c638946dc8fc71a2634948298e371b5e2bf40c98edf188a0a9c72393109f8f403c9b3863b1de639949d192c11cba4fc47a98c1718224df4590937122594c0e5908d2f26e139b680793670c763bcc73293a3258239749f88f531722305c608937d164244b47368f931bca396c9b3863b225a2a6472e93f11ea6403c7798e6527464b045c88c1718224df49818e3718362c6460c8e2b1f8e2cfc90d867325661ef46758723258a3e4c76c8c9b182e4d9c31d8ef31cca304480793a3258239749f88f5326fa32748968a9917224ccc60d8b19183238ac59f921b0ce6311498887931bea319c72384b51d9e04641e28dff27d6421c4e18fc71b7233ac9bb92650e063f7c6c48be31e954b167538f43031e02a47e5913b258a3eca736d1f71a5e47829f8d00f26ce18ec7798e6527464b049f88db91b463f1a9f8cc1126ce18ec7798e65182e4fc48fb900f26ce18ec7798e6527464b047368b21225a472468287bd182e30445c3934b20063a944458cd1172e2eac83753f1a7e2486c6268c1b26ce18ec7798e6527462c6460c8e2b167e403c9608ceb24863eac7c993f1243635e46268c1b26ce) (q (ReplayFast.packedGroup 6 0x479c0d7926f1d324f2421e8e7d27ca396c9a8c523094e47e28f3d1e71a35420633f8e99279210f473e8ee11256255c6e392c70cfe3a6464c8f271bba3b844958bb11b8e339433f8e99031e42045e08c991dc224ac6ef8dc71f5a3b0c6ee8e59101619fc5da93551e1a19ec5c49350a10310f473e8c670c76396468d8ef31cca4b0489a88a92101319e9378e8296ef4a5496052c7a4de2ec49f28cd3171e394c0c791e3258142064119294a79339646ef8faca6ab3a9c9f88ddf1f593a366098c0d1ccf399c94a4c5797863c7c76c534fa4de230c64989cb09b6462472091171e7631ec9a74b679d1e4e8c8a38c151826379c9ed4faba4de1e4c1e290931e522fe4748908ea00f46cc9988cd11d4a43a660a8c1327b548ae29184a724553e769378bbd27e23eb421e8e7d1d052d7e6d18d1b24de056c7708b5f0afa3b647ce8f9b11763b147a891d7236a10f473e8e830c763bcc87490071f9243047328fab1d5a3a9c9218b65226a37445e18f1f1b1e2e148a480651ebe2d9c9378d1b21d2056c7708ed91f3a2f0c78f8fab1d5a3a9c6488b6523ae44d46e8857d1f3622ec7628f511b1e46d421e8e7d1d0618ec3c885b31d9e466c1768ccd25f12d9e6608337213a333c9e9922d894e4b029e9cc911cca452484d8ccf27a6451c176926b1d1e4aa46dc8c51245943a668d926f02b615f47708ed91f3a3e6c45d8ec51ea23eac7568ea724862f0c78f8c9116ca44d46e88d8f02222e145af90e91b463d7c9728d211a262d9c59190631b864aa48c486050b664ddc65b8c831742445a5b3d26f02b6490c77091d7236a10f473e8e830c763bcc7328b67182a304c4c592039cca452484e909b2582480c8a38c5710822cfc74791bda37a38ba7d5cf9d1f3622ec0888b851b4645925b3cb4927464a548fb92c1066e3d9495f516d9cca452484e909b199e4b048a3916d26613e760ad8ee123ae2d7c76c8f9b1176268c69c8ee51e1e3e745c28b671f562f24746815b23ae268c7878fab179e2f245c28ed91f3622ec0aa8d3926aa3e6c45d815b23ae268c7878fab1792368c9555355a00e2d4c5ab916518ba34449aa4e8d9d4e3a3468d815b24863b845b28b53279244d2746d0071b464aaa7d5cb8502b63b848eb89a31e1e3b647cd88bb22563eac803895d1d1a42046d18d1b24de056c5b392431dc23b64772886b1f3622ec8eb89a31e1e2e147d5900712ba3a345af8f9d236a10f473e8e830c763bcc8608e6522922d940aa90a71c1e45746899135258e49bc68d815b1dc22d948eb90071f3622ec89a8b8512ba45745b38ed91dca2d7c7ce91b5087a39f4741863b1de64f4c19b8e9924de490c4358ee123ae46d421e8e7d1d0618ec76c857d0bce2a0c5b487911d9e39049bb8c392042210466691471bce2dda963d2c724de346c0ad8ee116ca475c7cd88bb226a2e144ae915d16ce490c76c8ee510d646d421e8e7d1d0618ec032857d066e338c15e8e990bce2da43c88ecf1c82333481091471b7221046f3926b25814b1e84e909b199e4ca48a39331205e396c7478e3718a238bc08b8ecf1c8e1e441958cb716d24b1c6c98dc10a523b2c63350819d4e3ab45d79080a1f3451c5f1cde72581319e7828fbc96ef2c8496053d3a4de39948a4909d2136333c994914716422ca4998913b1d1e4f4c9604fab9a362d9c5c28f9d02b63b848eb89a31e1e3b647728b5f16ca34e47d5926f1a362d240ad8ee11f3a475c8da843d1cfa3a0c31d8ef316ce3b647728e6522922d94230913505f62ddc6338ead1d4e3a642f3849315062f8c68d926f02b63b8476c8ee516ce2d9489a82fb08c22d2459a8b5f1f3a475c8da843d1cfa3a0c31d8ef3218239948a4832b0c0a26247238e7f16d20cdc84e91f724724b0492c8e8f18ae38ba5f1d377187240844208be325813eae7d5815b1db23e6c45d90f91d5a2ebc5e58c5c9f573a9c92193c92269490e77084931d314f269378b4902b63b848eb91b5087a39f4741863b1de64f2493782fb1692056c77091d7236a10f473e8e830c763bcc8608b811872341c15e8e990bce490c7d58f9b00ca05546dc884125822c8c711888b19c13eae810832b1312391c73f924516d23a3c19b8faaa793319474c53c7a78e451a632d26f05f6430473285e715064ddc19586051312391c73f8b69066e426c8fb914724b23a3c730cc511c5d3eae8a3909aa48739948a48be3a13a262c94a53779896407a633cf9b1176056c8eb89a31e1e2e1474690f917664212746cd15178a457a5bbc15b169e475c4d18f0f1a721d1c1bb84012342350c87c8b7702a92d9e5c2815b23ae268c7878ed91f3622ec2be90f902aa34e49828f51247e34c469e8b672342457c5ae9007169e2d4c5bbd0b116ee4212803c15b23ae2c5c4d18b19218533ce64992fb1e754cce7578e9b0a123f625e5cd15210943066c18d8121363a3c8a34f9d82b6475c4d18f0f1f3a350c0ad91d713463c3c8608cf71a5e3e6c45d8155134634e470792a123422f248588b7520cd43060ad8b1723ae3e6c45d912b1f9243027cec15b162e475c8958947146e430658c905aa657341467c90b0a33b124c7154c9b84e6363c6c192cd866e442264ecee118d63a625afcd1b24de2d7c0ad8ee11f3601948eb857d16b23b647728c9d236a2d9421e8e7d226a4b347538c9b25f6467499583371d32) (ReplayFast.packedGroup 6 0x2eb475e4e6fa4de34b49318bf3087a39f45f78e9f170a2d7c89d8ee11d0618ec7798e651db215f49b38f1d22c23a646e3850b1b4a02c418d8ea71ea2312c7378c9302ae12dc9b2832b0c0a262474590891c0637a494a920d1cb64b0471b8bff1aee220488589711b6a261c08592b11c563c7a929d26f24c62fcc21e8e7d17de3a7c89d8e830c763bcc732914920563df492e9253181e30345a48c0b26623ccc59f908f200e406445d8b0b1cb644846668e37250e3f8c94c8aab26724272799d26f1dc23b647378ea71d5a4cc46f391471cb62fcc21e8e7d1d0618ec7798e651692401c4ae8c0f181a423c3c98b85247e457c71b8d2d24ba2d9a929d26f17e610f473e92632276494c195916917de3a7c7be925d1d0618ec7798e651e662d2c8749259200e379c5859147199a396c5ba8e37247e0d0c29b8f7516463f8c5c28d392006222c6828cfd19ea2eac7114f33a4de498c5f9843d1cfa2fbc74f8f7d188a3a0c31d8ef31cca4a5479989e3248a38f46bf872723ee4b04324926f17e610f473e92632276494c19591691dc23a0c31d8bef1d3e3df492e90191cb638dc91f88bb22420d0c7ba9131188a2e148178ef31cca3b642be89e3248a38f46c08d7f0e4e3d448fb8b7526723e4c803936516463a9c8018bad12e6161c72a4f339dc23a6294ccf7d188a3b8471e89e31d31494e937926317e610f473e8bef1d3e3df492e8b851a7244ec741863b1de6399476c8df91d16333495a8fe324a649146908d811afe341c9829167068614dc45d8f752242406472d8e371f2e47dc99c9007164633dc8018cf511162eac71152539dc23a627cbd26f1f2d40668a391f91bce4cc29acce5b23f13f8e9378bf3087a39f4741863b1de6399427093b788c2401a666cc450a761c9c5ff8de30baa38f295ad26f1d162fcc21e8e7d1d0618ec7798e6525822ddc7468c0f21c13df677081a11d312fbe9378bf3087a39f4931913b1d0618ec7798e6517de3df45ba92b5200e4be466683431eea4e828b7c2991d31333693784e117e610f473e8e830c763b8476c857d273e4aac75691691d4e0cac7238ccca56b49bc68d8ee117e610f473e8e830c763bcc5f78f7d16ea2e14931902f16ca3b645918461256a47e472d8d951c1e38dc9838b67264a2b2c93b8e2520063d0c77a8db913da3a9c350913522ca4bec982924325b54c9667e8461164642a498b93251c3e2f845e4916ea6bb3a64973c5e71e3d2f865658741170a34e48eb916722ca4b9c5f04d9586863dd49928536a56b49bc5f78f7d16ea11845f9843d1cfa498c89d92590c0a45a495a83430a6e3dd499252b5a4de3b845f9843d1cfa3a0c31d90e91bce451c72d8e0f1c6e49643c98b851de63b642be92b522ce2d9c666925d1d4e371c6ca51699a363b845b28ed91ba24c1475691351d4e312c64988c324863cea5bad26f17e610f473e8e830c763bcc732914920564b045bb8e8d26d330549438b3e9efb3b847be8ea7024e4da47708f7d1d4e049c1a18b75175e350c3c28d4a96eb3b847be8ea7170a3b647568127068644c40a791d71e1e10d45d68e54a6d3368c6ca5235868644c429b8ed91d5a2e1469c8baf1caa0c546838d4316fa2d5c8564d95a4de3b647568b851a722fcc21e8e7d1d0618ec7798e650afa459c95591651a2a3444803811f033604445ac8dd9175e395451d90ad16ae388a7becbf3087a39f4931913b17fe2fbc6d98dad19261c547be832b0c0a39046fc90df1d16421c8448e03211a365491a926f0afa3b649318db317de3df4720832b1d1618148438e031bd22fcc21e8e7d1d0618ec7238ccd1b2a376489d8d39205e3bcc73293691b86172c7de8d451b461a3c8fb886919f6497c6eb9007091627bc4028e1f21d62dd47078c34a46b48d46da89870c06152c8b44c35a34242c29b4d26f1db24bec9318db31efa39041958605210e4224701857d1bd22fcc21e8e7d1d0618ec7238ccd1b2a3c7c6ec862322761c546498bff0f2e180c6d78db5130201ac6e093690f4e3d449828d3f1766224461a8ff6a6d332746c54c35a33e1eea6cacd1b17e610f473e913b0e2a324c5ff8ee116ca3b6489a92fb09b646243cb8d951b2e362a91ac0a7202204cc7054f7d9a36498c7708b6525ae44d2931d26f1ed23b4c9c693daa5af21047708ed925f631245f9843d1cfa44ec6499025096e3a625f7d26f1a363b845f9843d1cfa3a0c31d8ef31cca45248158b65181e303459f8bef24de346c2be8ee1181e303484787931db24cc46f3914717e610f473e8e830c764b5c7538ccd170a3bcc7328b49200e25747379243260a457c1a18f7524c644ec817910713122d947be830b226a3bd497d923497df4a1c2539134a5af49bc5f9843d1cfa3a0c31d8ef31cca2d248038c0f167e30348a4902b1db23ab496b8d1b1dc22d942539134a5af4a1c27092d706fa3df27c2cbad1f053df69378bf3087a39f4741863b1de639945a49007025a13847854e6fa4de346c5f9843d1cfa3b84931913b181e30348838b6521ce230c89a50e793123b849b28e989f2f303c60690e09d1749bc60a8c1321c14e4e3f193929b97372c76c80951f4d342e5af936697e73b848eb91b496cf3a3c8a38de716ce4cc497c4ce1999e2f2e84e93309d0f49bc7359241183646d4743863aa103326433f8e991e4e37745e988f32102))) (q (ReplayFast.packedGroup 6 0x2f6c81d8ecf17e610f473e8f1b1d0618ec7798e6516323b6458b91d70afa371c76088bb22423efc60d8673188a4c047be93111ea23a7c8fb8d3108d633e49098f5b146e305a760d26f170a2d7c5f9843d1cfa3c6c89d8e6f17b22f6c81d8e4122d23a0c31d8ec124de39bc5f9843d1cfa3a0c31d91f91cb63c6c89d8bd917b640ec7209169247e38dc1c08ecf1de639946228d73262238348fb8b770c924a82760cc1b1a5a3b027dfcb5f1a5a458a737d26f17e610f473e8e6f1f7e3c5c68d8ee116ca3e9c89a4f17a7ca478c72d8f0ba1d247e27d3d26f1db23e9c78f856d1f7e3c2c7998c471cde2fcc21e8e7d24c644ec741863b1de639948eb8f171e1606bc5ba4f1796ce35e47a0878124b24a540d793729f4f346c9378ee116ca2fcc21e8e7d1e163a0c31d8ef31f4e2d9c5ba81af226935766998b8322c53b266ae8ec896eb49bc7df8f331cde2fcc21e8e7d24c644ec741863b1de639948eb8b7517ba2d2c99e90069f4f498c7d38fbf1e163ccc7708f171d3235e47708b5917e610f473e913b1efe0a647664f7fa48a3a9c5c48435175a2fcc21e8e7d1db215f498081a11ea23a7c69b8d3f0cf611ac7bf8ff69e2f49bc6bc8d5b17e610f473e92632276325c7df8f0b1e66311c62c8e6f1d0618ec7798e6523ae1e4c767925900164a549b98bff21262fe42c0903b22b6300c6038ca120813dfe7bf8e549f4f49bc5f9843d1cfa498c89d8ee11d0618ec7798ed91f4e49bc6e38ee117e610f473e8e830c763bcc76c857d1e2e2d9c6bc92ff1d4e25cc7a88c532492002c76790369f4f3c7c7d38cf31d324d345b34fa7a4de371c7858c471f7e39bc5f9843d1cfa498c89d8ee11d0618ec7798ed923ae15f464c8c97193a3a649a68b670a161bb418d8ea71f4e3a7c7a8934f217e12dc8c481571afa0e4c3c8901f0d8a48ec94f921b196e18141138735031213a461d8c892112380c6ff8e3b17ba3afc80b8ec6a06f491474c52ff9926372c79c4f179b8e3b8476c857d0a163a9c6498dcb1e7235f418d8f509d8f06046cdcdb5130d4d369378dc71f7e3c2c7998c471cde2fcc21e8e7d24c644ec7708e830c763bcc7328ed923ae15f46bc8ecd248a278c75387931d9e049c4b9925900163a7c7a8929518a64dcc8ad84e918bd3b366bc8c97188e372c766934d22b53c2e68d8ee116ca280c89a4cf39db215f46c7831b1ea13b3685f800aa69b219c1f6934d203d314e76c86d10caa3c7a980cee11f2727cc74c50bf9b96324c6238ee11c82407c25b8e989e73311c15e92491e72407a764c78118da33366018c0721294b5e9228e13203d330e72390469dbf36d476f4f7fa24e023a808c2551b153f8e88a910d044a1e5c34f8db497df2fcc21e8ed90afa34fc6a38f51028a3ef2979d2f31d4d494e0ab9364a6772c0c7e6800b2222311c13f87512676337a7dfd26f17e610f473e8e830c763bcc7df8b671cde4cc48f18c0b24c644ec8eb86ff01962f727dfd26f17e610f473e8e6f2662478c6078c0d1f7e1be41e292531dc2278c74c5253a67e1bfc8dc80cb1a9939be9378bf3087a39f4741863b1de639bc5b392530f262fbc6078c0d211d2fbe9378bf3087a39f49318e830c763bcc7378b6724a63b3c08c879324b22fbc74f8dad1fc61c9c5558ffe9fc749bc5f9843d1cfa498c89d8ee11d0618ec7798e6f16ce494c723832b22d212d476781190f2649645f78e9f1efa2e146d6902f1cca3b642be8fe324de2fcc21e8e7d24c644ec7708e830c763bcc7378b6724a6391c19591690f2637a472d8e05002612d4767811911ca0f1479492591c0642246228bef1d3e2e146d6902f1cca3b642be853b17fe378c6d18bf70baa13a405390d51dea36d4603901124de30146018bf3087a39f4741863b1db215f46bf8e911fd638dc6e08703157a264c692923f1ea23f0c7de88bb1a8220748938f7ea02347dc8088d2f19864b5c1a188bb1d4e44c489091270f5a33349378bf3087a39f474f8f7d205e3a0c31d8ee11b0214a47488ec91fb638dc1718e991f7a142467d8fc326c242fa666cf5112e639546738b811f7a0b8c4c34cc39b42330a7f1cb751fc633349378fe317e610f473e926322763b84741863b1de639bc5b392531c8e0cac8b484b517de3a7c7be902f1db215f49508343117644c47ba91211f264c049378ee117e610f473e926322763a0c31d8ef31cde2d9c9298e47065645a47f192a106863dd48178bef1d3e44c47c988bb22422e14629832b096a3df45f9843d1cfa44ec8178ee105c638d474c936512e23a9c77a87ad12e62eb472a4c539f7a0be467d9212a6033d449808f7d17e63b8467d92131b8223c47ed8fc30a123a62980cfbd05c6184c7ef4ccda3ee33347de930118a63bd47668dc10e063d446988d4122ce22ec8938ff712e63a649b28ea69d9b3b847668e9898a749bc68d93011dc22fcc21e8e7d1d0618ec7798e6f16ce494c723832b24c62fbc74f8f7d188a44ec5b28ed918a602a489a8cf31d4d314e44d8c531fc63c2a629d26f1fc62fcc21e8e7d24c644ec741863b1de639bc5b392531c8e0cac8b48e650f6643ac955900716462f82980cd1b17e610f473e926322763b845f78e9f16ca269489a4ccd85c6264c7a589a51fbd465e87f9196985331246144f33a4de2fcc21e8e7d1d0618ec7798e65229247dc84e90e8a41b) (q (ReplayFast.packedGroup 6 0x1b0c5a990152009484e8588fd714e6468262ecd31188a39bc5c28b191dc22c5c8eb8e2f1d320a647538bad1aa2457c0a790c31d7a48d47874d51970a34e408f819b1aa23952827d26f1a362e147708bf3087a39f45b2913b244e4a4c2919134a6ff3b8476090ed27163a9c69c8b851cde19cc6228c172602360471783c51c0a004c76c8ead26fe4c945ac84350222361c731904f1ab62d2c5f9843d1cfa2eb475e8e551a2a28ec6a8919f16da1e1481f8c5d22794c969378e631cde11ec5a58ee117e610f476c857d1e3e37640338baf0ca630c45b68d511f0a39546dc87ad1d32179c86b8beb0166378c77a902f264930b66168cb89aa3341458c8b1723ae1b3451d90c3164e388a9bfcee11db24dfc68d87551b923b048768c171b0239bc9808c451c5e0f147318ee127163a9c8278e051ab62d946c38b59207e044462e8d510a4644d29bfcf1f03723a6262ed26f165a3b8476c8ec121da4e2c7538ead170a2fcc21e8e7d17fe317474f932498bb2e145a58b19162e475c3c28c5d06fa4dfc82c8cfd20ad31769378ed91d5a2e145f9843d1cfa3a0c31d8ef31cca4b049028cfd1b46459467a8342a09f3b647568c451cde19cc5c28d3908f62d2c6828b19162e475c5c08c331856194c6e48e550d9a28ec32690c321f62c9c711811f1b464592992d22725254e2e7379301188a360471783c51cc619cc23d8ed91b2a30cc6488f111e3d36569c98e6f260231146c08e2f1c8e0cac770901f096e3a6260bd26f1d8243b46228e6f17e610f473e8ee11db215f46e38c171cb6385c76a913b1d3e049c7538c9311223d448fe8e4706564e4c80f84b71d31305e68d8dc71d8243b46228e6f0ce62d2c5f9843d1cfa3b845b28ed9228e3a8c6f38c1722763a7c0938ea7192644d497d88c31e760cac72393111fce47f484d923925824c146ca92a0982f49bc68d8ec11dc2371c8768b65182e4e2c68d8ec116963b84751914716ca4c9489a8d2f1316426a9c5d2930a4644d260bd26f228e379c5c28e6f17e610f473e8ed9227a305c68d8ee116ca148c89a4c17a582489c98291691c2647f29c9d3931db143b69378b4b21da305c77c8ea327162d2c77c8ea319fa2c9c8a3904f17e610f473e913b1d3e1bb46698c5d1a363b845b293251a5e426c4c5913498bb4b04114909b247234bc62e8343117633d4890895524254e2e76a938b1c4d305e9378b8517e610f473e8e830c763bcc60b8de7228e4d9c7474c17a4de346c8768c17170a3b845f9843d1cfa3a0c31d8ef316ca4dbc76a8e9f26ce3a3c669914726a634bc84d898b22694d4e5a58ea3228e4d4c992822925814d4e84d923918ba22ec890935326ad4dbe5c28b5f1c4e34b48b14ef9a4de2fcc21e8e7d1d0618ec7798e5b1d1e385c3768e9f1da9413e9378bf3087a39f4741863b1de6379c9c691471d3e1bb47474c5da4de346c5c28bf3087a39f4741863b1dc22d9476c91671ebe457462e8e0f1ba24c148b48ee51b563a9c71b904f22694c965938b8508c23654992915d15963be29b3cb5f26cd305e9378b8516be2fcc21e8e7d22763b5471393679a5a458a876d0ed26cd32c613992a899e7346c5a58cf2a6cf49bc68d8b5f16963b845f9843d1cfa3a0c31d8ef316ca4d9c7478cd3228e3a8c70b8de71daa40bc89d8cf31a3633f45938de716be4d9c7708b651db22fcc65893051d5a45a489a8ea71312230c6258e7f182e148c74c8f791a5e4b047e1936f19b932c67378cfd164e379c5af93671b662e1423d8b4b1dc232c45f9843d1dc236e40ab853b1d4e4b047c292071e4132c66588de71cde42e45f08b27170a34e46829003111627b48b28343175a2df285cd2c10c8a2ffc6148b0b1c0642e467e8b271db215f41a18537246a33d470f8dd91b5e370c64b8796a1734a84114909a99633a9c658814f068614dc45d90b919ea448489291271b5e39cc6258e6f1dc2490c60b92131d3237049b28e7b1ed539ce739857d1db23d446988d391a0a2c5480a9213268a339c66e8d3f179a4022739d09b02de15447398e9899632e1476c857d22ce45949508d310222426c7a88ee5248632c2679c46124724b0434791349ce70c6456b880b1ce5305e937924317e610f473e8e830c763bcc76c909b21821c0c65892b11e3d2f865938be0a1db49bc5a58ee117e610f473e8e830c763bcc76c90ed24de2d2c5f9843d1cfa305c68d8ee10a163a9c0ab8c4b1b8e39bc5b28ed90afa327474c831b06324d947a8898918c6179c78f8cf3269e44d260bd13b1daa385c72d938b1d4543b67478cd3228e3a8c70b8de7164e3b54817913b21da055c29d8ea725823ab42308be11e4143b65a58e6f1dc243b467e8b27162a34bc51b8ba7215614dc40287c51c1e4d12876d09b02de43b474c4be18f6643ac5f050ed9cde0c646e3847b1dc23b642be855125c6089c45a93651fb63a9c38189731ea139ce9b28e7320714e2e67e8b271a5a2e145af8d391a0a45841078ba3174e4e2a7dfc1571dc239049b28e989d8349bc7378bdb17b23b845f9843d1cfa3a0c31d8f1b23f240ec89d8e5b1c824f945c28ec11f7e49bc7608e6f17b22f6c81d8ecf23f2396c5f9843d1cfa3a0c31d8ef31cca19cc6228fe724ba38f49888b771c6e15648fb8b21266a43b27dfcc1b1f7e142c75386ed1d3e055c9b28e989d8349bc5c28e6f17b2) (ReplayFast.packedGroup 6 0x19cc6228c171efa156471e83c519e63df46228e6f0ce6156471e83c508f63b8420992e31d3133ce679855125c63a62679cd1b19e63b048768c171efa311473786730ab238f476787911c8e0f143c98d5b17b63b845b28ed90afa468c894926f1d8243b460b8f7d188a39bc33985591c7a38140098e4706560f147318b8508f62fcc21e8e7d1db24dfc73790ed1efa311433985591c7a0f14723832b1dc22f0c62b8e991922434423d831925c612dc10c90d7203e1f8c8c0537f9dca019c9bf936f057a44ec329922718624a4c26093c4a2533a9c4b98f511b0244a462b8d871b1e42548a58613198209cc89a51299cde3b8476c8ee51d320c640dc85e7208d4a6672893e51ea6478c817913b1cb63a8c5cb8cfd25323c8c1ba8381082644a496093431aea357c5a58e5b1d4639bc209838119fa2c9c23d8c9d1a362e1c7378ee116ca3b642be92770f0a42ac0aa922319a61bb48008f711ea22ecc5d68dd91d4e363c625934f2269357e74f8d5f02de334c74c831925c640e499389d5223634247fd8ced11022fbc7a88c691a6a44ac83c5343a5323b847919129258239bc2098b4b1cb63a8c67e8b2717e610f473e847b162a3b642be8cf127da4cf46698d5f1d3e4d0c3c290ab15961f147a193451d4e34dc9c55223988a270c9114d5f9ae6311473783811dc215647d483c525c63a62894ce6f08262fcc21e8e7d227611ec770822919e244a47378b4b1dc2396c7518cfd164e11ec74c8785215605546af8e6f0f0a42ac3e28805162a3b846f78ea71b46049c5d68fa12689357e66986ed1ab944a674f86451a4e1e249718e98a5332d2c72d8ea319fa2c9c5f9843d1cfa44ec81792991d3e44a46af8e6f0aa22fcc21e8e7d1d3e40bc23d8673188a270c98883c521a608a493b92c09abf334c3c293c0a25339bc5a58ee11cb63a8c67e8b27172e11ec68291d719e234a474c8785215644a482b93c120aa235c51d880519a6357c9608def1d4e2e240938bad235241cc6868d43023e0c541078f951e1e2f4472a52779cde2fcc21e8ee11d3202cc3c28ef521562b2c93b4def84d20a647058def1fcd357e6948b4b1dc23a8c67e8ed90afa4fb46af8dd71d4e11ac9c5d38b1ea1357e5c48cfd164e0df49f68d5f277e389294cd29919e24a646948b4b1dc2396c7518e6f1d320c6456b8c2f22d22b5c6258157192612dc789832b1c8e37e469392c1267a4ab466951699d4e2e245d6916924de39bc5a58ea319fa2c9c5cb847b1a0a31142ac93b31c7a30a41e292c121a64fb46cf901513de19f48798f75111633ba8b4ccd31e3a142c68d926f1f3601940478155185e39bc7708e9915ae0c645b28b4b1cb63a8c5938b971a0a2f6c5ec8b89175a388c18a888b1ca636e489a8cef258231243228c2922d233f4593933d27824b046d78db6a2d34ecc66952ad8ab238f2693c645185133be9f69002985f39bc7708e9915ae0c645a58e5b1d462c9c5cb847b1a0a371c7be880b18f6334c7538b831aba4cf45d681552582388c624864518522db43c48e63185e434a94cce6f16963b8472d8ea3164e11ec5f9843d1db215f40b785512532371c7be8cd3270205547cd80651d320c64971867f10161e2445a8f511d4e30a469f8bad2582467c7908daf03be33bc7ee52999cde15440b78b4b1dc2396c7518cfd164e11ec5f9843d1d320c649718789078a22d494c8c2919a64b045c18d27255a4f047908daf1c6933ce76090ed182e3df46228e6f0ce6156471e8e050026391c19583c508f63b84679916916b2325c74c92e308261544827920d1d4e055c5b05169a2d22e1469c8b4b1dc23b642be8f1f1bb24dbc7538baf1aa242c499281b91d3142c65c28ed90afa3d44858909e99e749bc76090ed182e3df46228e6f0ce6156471e8e4706562e145a58ee117e610f473e8b651db215f489d8ed5271a385c72d8ea319e648d48768f7d188a39bc33985591c7a3b3c47283c51e523b642be8d211a5e34c46928cf11ea23c8c2a8870306ea33b291ad23524de3b845ac81111cde2d2c5f9843d1cfa44ec76a8e171cb63a8c67e8b2716ca4e346798f7d188a19cc2ac8e3d0f262e1476c8eed1b86484c9828ead24e23a9a909d26f1dc22d947378bf3087a39f489d938d16963b5470b8e5b1d4633cc5ac8b851ebe22ec8938cfd02222c9c7768dc30a6e053c7be8c450ce6156471e87931a72341476c857d24263d449388ea7175a3af291acf1f1bb24dfc9139167252648d475382bd098240849c990b0a41b0444906504fa4de2fcc21e8e7d1d0618ec6978d25278f4f1c84d536f82ae324c15e8f12a6ff346c7708b651db2374475691351d4e2a4c15e9020a4272d6469f9212982f3b045a590ed182e4dfc9b78ed9260a413c68d857d1dc23b649bf8f511a624c1460b8ec121da2e1469c8b4b16322d9458b91d718ba391c1958da322ce053c29b88bb2186449c9a98cfd1a0a2d6469f9212a6a73c7c6ec92351d4e3d6489a536f8afa3b647a88d31260a34e46828b19162e475c6b98d7f26de053c29b88bb2162430c8938b5919fa34fc909536fa4de15f476c8f511a624c145c28bf3087a39f4741863b247e459c71b8e5b247142c62be8ed91ea2376469e8d31260a34e46828b19162e475c0a783430a6e22ec8619121224a449c67e8ff71fae2ecc6a590b10dca477c3c281df2342)))) (q (q (ReplayFast.packedGroup 6 0x49bc8f153e5a4de4f925eed26f17b94fae93793eaa71b49bc9c653b1a4de4ec29dad26f27694ca693793289bb749bc6ed5259a4de4962923d26f248d438693790e0a20f49bc8834fb5a4de3ed289ad1351a353a0e9378e82a08b49bc8224f49a4de3d2284bd26f212d445e937911698e349bc6385035a4de40d26a4d26f1a913ede9378fb6a11f49bc84751b7a4de2e7c5cc91b71f693b569378ed49ca349bc728512196b210d45eb8bb11ba23954047864d17ae2ca41ea91ad1a3a43f2988c3d517ad2cf668d8ee11db22d646d3843517ae2ec45b28b3d226a4c440478f9b22c54c4672a8ead14064c4259ecd1b1dc22d945eb8bb116b210d459e8e53226a395476c8ead031e2ca48b18155224233e41ea90aaa24349bc5f9843d1cfa3a0c31d8ef31cca4524678909d1ea606bc960531197ae2fcc21e8e7d0d1e4b1a80cce5b21d2406259ec08f1f36458a5e5cbcb1e653b0664b919a97af346c9378bd71d823b845b29135167a36b45f9843d23ae4c448908d1b1d823b845b288a9226944865018bdca623346c9378ec11dc22d9489a8bf3087a39f489d931110463c6a988d26f17ae2fcc21e8e7d22764e349608ed51c2e396c59e8ec118164be499e860719e12f5e68d8ec11dc22d940d791349cdf385c72d8ea2a1cf21ec89d8e9f0c8a3afa7bbcf771db12cf668d8ee116ca44d476088a924de3b045f9843d1cfa3a0c31d8ef3167a3b548738d1b24de2fcc21e8e7d167a3b5489d8ec1188e39bc7708e830c763bcc7328b651af219cc5eb8ecf1c1a4c4489a91211a3649bc7708b65226a3b046d68bf3087a39f4741863b1de639948eb937321da4a52890d0ed23ed2f5e68d8e6f17b62f647708b65207643b489a50e798363a3c8a38de71ba649bc5f9843d1cfa44ec7608dad23ae36840659372a2e32f248b850ed90463b0259ecd1b1d82311c7708b651c2e389c72d8d7923f23cdc0658b3d21da3b3c00590e717ae4d2c032912126723c8c13f8f412269439e6e98ec0a1db49bc70b8e5b1d82389c79b8b3d23f243b473786731af2311c76c857d1c3645448739329260233e49a58f5100ca34dc2359094a1cf49bc7138ec11cde385c72d91f9019643b4339931b188e36b45f9843d1cfa475c70d92bb26524dcc89e5095a2423d6a8ccd19921293b0668d8ee116ca44d49378ec11816439c76a8e511c2e396c79b938d1f7e3f241a18f7526964d449604fbf94ea4ca29b3c6ed26cd439e9378d1b1d822fcc21e8e7d1d063b845b2902f227643b47a9913521ce346c7708b65226a3efc6718d1b1dc22d9489a8fbf20e23a9c6e38b8516923b642be8f51260a34c45d6920d16b235442be8ed91ea234fc98283430a6e305c8ef8d4b215224948ba4d51a2be25746a850e79d3e2e145a48b191dc23b6458b91d70afa1e148738f51260a22446988d3f1e1e15f47708ed921ce3d446988891260a3a6442e8b85180239bc5f98c4b19264bec46184b7204a181411390891c0637fc3018db5050a02cc6d1901722ce106c60b80231f853c3e7538bad1e1e46a48af895d20b1439e7708e99170a302c5f990e70f0a2e146058ee11db2475c6e3930124863be47538f371d5a2eb48989180a1cf439c3c28b851db2049c7568bad1b2a10d49068e551a2a4f426cacb850f0a049c76c8ead1e1e2eb45a48b19162e475c2be8b591bb2350c8d4918120b1439e7538c931186439c6ca8a751cfe3be47bc91471e6e3f0c84d83ef19f2497a787cbad23ae44c60a783432262352c72a8d43086a3c3a8c0cda32555338e33f8e98a0e33b8479ec80b1d313efe4d2885d1a7230047378d0517e610f47708ed90afa3efc4d2885d170a30046058b491cde3b8476c857d175a3cf48a38f371bce25748388ee11692300442e8f3d228e379c6058f371db23ab44d28b851cde2fcc21e857d1b9210d43d68ee51dea3a646718285024a260456b9017031a0a247d28df92216188c9e28a531952179c03592c114ea3d446e084e1209e25cc60b9166a0e333cc7a8852920e20d0c7ba8a7521364d2c9608df106323a627dfcea71896324c97d8fbf21ce3cec3a78605044e42247018dff0f2e180c1718db51d323ef414281250d42318c6808d47202e32cc20d8f1f1dca4aa47a891811a623b146d4814f186a14da838cfc914ea426a79ed26f134a2eb47708ed91d5a39bc5f9843d1cfa3a0c31d857d1cb63cf49378e5b1db23ab45c28d391cde341458c8bf3087a39f4741863b1de6399458b91d7023e10044ae8e37218646cc6a8838120e2142c5908e8f25324b0279ecf3d1b9210d43d68ee51dea3a64142812513022b5c80b82891f4a442c3118a531952179c0358e371ea2370491f8973182d3cf69378ed91d5a2e145f9843d1cfa3a0c31d8ef30afa33cc7a88f3d1cde47f472391a29e7b3a3c696850b1e79468e25a89a51dc214a47748e9899e73b647568d3112e63cf68af8f3d1ca9305e45d91271a6234fc7fb4ef9a4de2fcc21e8e7d1d0618ec7798e8f1df24d9a99acde721360cb496050ed9a36302c5f9843d1cfa44ec8768ee1266a2d9453a9134a66b49bc98d92c11642385c72d8f3717e610f48eb8cf1266a4dca876cd1b1dc2385c72d8b6526a244d294cd26f1cde1564622887b27bd3b069378e6f1a0a3b845f9843d1cfa3a0c76c857d1d822d2c23d92991cde3b0423d8ee121da) (q (ReplayFast.packedGroup 6 0x341459493e0a78f2fcc21e8e7d1d0618ec6c18d77278d41868308ee117e610f473e8e830c763bcc7329017163214dc5c28d3916ca2f5c58b91d71ffa34bc7e48ea3200e2d1c82e905920b6430c6828b2919f2396c7478b31272e385c71b8d7318a238bc83b8ed51d9e348c74f879127c241f47994ffda02e2c645c28d391db22f5c58b91d70afa3ff4592904f022225745ac90591bb234145db811f21e5413e8278ffd1dc22d946d19135202e2b2c29b8b8517e610f473e8e830c763bcc732915d1e6634849168ea3200e3a3c6288e2f1d9e402c74c507d998214a489a53e1970a34e45eb91d70222047c9f0907ca0171e44973522d866e2f5c5928ed924d636e4145922d17e610f473e900b1d3e301a916cf1f18964ac2827cffd1dc22d946d19135202e2b2c29b8b8517e610f473e8e830c763bcc73291491db22f5c67091d1213633c44ae939f2706451c76a8f33209e3a7c74793d30a523d3c78f811716d13ff67708b65226a2fcc21e8e7d1d0618ec7798e65202e45247fe8ccf213a48b28d4c4a725813ff67fe8b4b17e610f473e8e830c763bcc7328d1f8d1e29d45bb4ffd97e610f473e8e830c763bcc73291b323a21a3c9604f339db215f47a89305213d418629b8da31c1d405e29b90171b46383a80bd017170a418476c9017260a3ab46e7865b0a6e2e145af8bd71a5a368c7af915d1f1a2edc34a916116d62f5c5958b851a722a7c8798cfd20c541866d18ee11db24c147568ea716ca44d46e890611d32490c6258d2f1a422d245f9843d1cfa3a0c31d8ef31cca3ccc5f9843d1cfa3a0c31d92e70f223b3c922898b27453cce8278f3323ee426c209888100e6451c7479151078a3b3c79487911ffa359465b50619db24c147568dcf17ae2cac32d85371a723d7c7c68695178a4182973c3371db2326c9738b68a0c3341467e906120ce468468f50178a6e368c8ba4f0f9d1e43e28bacb851db22f5c2be916722ca47b40888b591bb1305e5c28ed917ae1fe40938ead1f0935465eb8b831e9948366c092449f7f35f49244b37a11637d459b4d6f97ae16bc2be8ed91f422d646ec8d3d176e22446a550958716314479d4fa191222f5c7708fa11d4e2ec4645901314754bae7a98cf09f43315c4488bd71dc22fcc21e8e7d16ca2ed469f81c1233e14dc7628fa116524bac2359135212a22446b7509599a643f49f25295a2a2346e723832b1b19322e5c48c8a9f432d644488fa117ae224480987ba9f433e8469f8bd09f432f5c2d78b2911222ed47d04d8d8532314425b901ea0272ed48094c4390ce407a80ccbf3087a39f49f291e320312f467fb8bd11edd35be7708b65226a13ac2358b5917ae2fcc21e8e7d1ade426c8a38e5b21fa4f9476290130a6d35be6288d5b1db24bec6488d7f1ade40bc603ca7513163c6a6b7cd8717e610f47de8d97128635548c4918b231a35bc603898b14ea30745fc8bf5188531e66cb8943233543f65f9843d1cfa3a0c31d8ef31cca43f27facbf3087a39f4741863b1af635c49e3512396b22f5c5d884350afa3b6459e8f510cf6395451d8bd71a7e0f548cf50fd9406208c45491f6a02734fc0e0919ea1ef2f5c58c85af21ed448669f8ebd87aa467a59ecee116ca2cf41399134967b2cf45ac8bd717623af4937912120262cf45ac8bd717623af489083d519c6363c7708b6521fa36046f48cc10a5244d287ecd8f16b22fcc21e8e7d1d0618ec7798e8f19a6451c9f2909b1dc22fcc21e8e7d1d0618ec7798b67086a2d9474c831921fa14a489a5013a0ae43be6c7930121da330465b886f1b822d64877901316b22f5c5d88bf3087a39f474f87f90b5e339404791231ecd404e7288c4d1c5e1e4c7679087211637d400583a71cbe456c6158f1b1046308c60f90131d824aa47fa8c791b1943be5eb8bb117e610f473e92631d3e1fe42d78ce5011e448c7b350ed97ae2fcc21e8e7d21da43bc93185af1d3d43be3c88bd717622d645f9843d1cfa2ca48769263248e3a7c79987f919f243ba876c7911d9e4c048fe505797ae2ec45f9843d1cfa3a0c31d8ef31d1e334c8a38e171652426c76a8cf91d3e1fe42d790ef99ca43bc82b526f97e610f473e8d7d1b024f946694de99b022fcc21e8e7d0f22001c2d98ecf1e023d3c6f48e5b27ca313499f83ed22b53d3e3c88ecf1dc23d3c74c50fd97e610f473e8e830c763bcc5b38cf91afa3a3c8a38de717ae2ca46718bb119821e4474e90fd0c9a394c6dc818f1fb619149604ce39dc2338a890cb5917ae2ec475e8b3d17e610f473e91212602334c5a793e4a2432cf4890926f1b06363c5ac8bd717623af45f9843d1cfa43b46c18d8f1dc22d645eb8bb11d7a2fcc21e8e7d1d0618ec779870319821e447678e99248a3a3c6698d1b27c943b68768ee117e610f473e8b6527ca4a5419b9134a1db396c66991471bce2c647a08e511d3e1fe467286cd011e193489190f725824afc767879121da33025a7cbf3087a39f4741863b1de63a3c7a050ed9b8243b287bd0f717ae2ca458b91d727063d0c8618b4f21f93d066d086071ba543b65f9843d1cfa3d9c74f52959b06363c66080071e021e447678bf3087a39f4741863b188e181c8ad86ff07da454460d4ebd82223af268dcda10c0e374a937c3d517ad4ece93793b2a7bf49bc9ef5373a4de4dca78dd26f1e353f467e88d1aa3c7) (ReplayFast.packedGroup 6 0x3bcc7328f1b16ee306c81788411b024eac5aa52039bb232446c792031696477c8ba5203a40639e47e48d771b024cba73cccc10f2216cc72092a905da33cc60d5367962e2c647fe91d7215e25747708b65226a2e145f9843d1cfa3a0c31d8ef31db22f5c2be8c171e663a9c9c9924316524d9c73c939b09c245941a18f7525a64d2c6dc90c1245a49fc99493d3205e3c7c6ec8b55176e4f8273cd3671dc2305c7538b1716323ff48eb90af12ba2d2c5c28d3917e63cfc93f8da322ca45d473c90f923523604628924317e610f473e8ed917ae15f48178e9f15263e1c9588bb71bb146a69c691a91e35477e69c8e791f914eae85290a717e610f476c8bd70afa364c6c78fbd1bb2003c68093aaa1f32fcc21e8e7d1d0618ec7798c1b1d1e129c87c517597e610f473e8e830c763bcc732914923ee42748d4532f970a34e45f9843d1cfa3a0c31d8e7919f2334c9978e36a4ff10f473e8dc10a521e9c4708e9f1d763ef47e1932919f624746978fc9128e49fa79fcbf3087a39f4741863b1de6399453a868f16ed4d9e7708c171d4e2c5c58c8ffd23ae42bc5a58b8517ae4d9c79f91750686477c9219393162e2c648eb90af16962fcc21e8e7d1d0618ec7798ed917ae15f41a190fb272e430480b8bd917b6480c6ec8bb727b24f847de87a719821e440038ecf183a29d48b651dfa72e40bc78d8a75265145d658c8da322e9480e80b8bdb17b22fcc21e8e7d1d0618ec77990c124864e4c648920325ce001c2d98c1d05da4aa280bcbf3087a39f4741863b1de62d9c80b8bca9e7f25745c28b25051613849698f3f22c92d5692193931dc233043c88e4120422a0c74c4f3397ae2ed4799834321f615f47708ed91ea22d9489a8c171d4e3ff45eb91d716aa477c59a8ffd21522ee4814913322e63ff49d48bd6a2673b845b29135182e3e8462b895d16960d0c8998f75029e42d46988ee11d4e2d9489a8ffd214642845c28d3917ae2c5c74c8d071a7e2e7459483d51c46467c6e39201128e4d2c99591a114e616ac662803d1e5a1f44755900d0ab548066488bf3087a39f4741863b1de6480476c92fb17e610f473e8c5111da33ac74f93291a36386a900cc1b1d1e451c53a909a973b3b8469f8e9919223b6497d8bf3087a39f4741863b1de62f5c9318b67205e3a7c628829915263cec3028c791f7a2c1c6808b9ca3bf2d6477290b323be480469e8d6f1b86418c5c28ffd1a0a34e45eb8b291c462fcc21e8e7d205e3a7c7de888b085a25746988ffd1a722a4c8388ee11db24bec5eb8e9907aa2a0c8cf831b1b8a408418c89891c823abc3118fdb00d62fa4659910aa0c73b5470b8e5b271a0d0c7ba93a126a24b025aacf331ffa2c5c8eb90af16aa43ac8315021a04230e481150f3a1e639ec7744dc5952641c459a90eb029e3b6497d8bf3087a39f4741863b1de639948a48b6718a243cc1958e411c8e3e5c3118ee700d6333c6d18dc5265641ac2d591a0a1e7314415e9020a05334c45c28b5f0636458a96dc6a125b533ae6288a930ab233ac79d4b9da14a429c7828583173a40a2679cc911dc23b6497d8e99053212dc9bb506397ae2cac67e8da320c52d565aa834317ae2cac1ea8cf49e6715f476c8f511a623ff45c28bd7162e475c7998ec522ce257485990af176e34f45a990ac982f305c32690fb1632368c8bacffd162e475c9559175215d2f2e5f9843d1cfa3a0c31d8ef31cca45245e55017a60241849738791000e3b3c95f92b4982f305c5eb8bb1170a2fcc21e8e7d1d0618ec7798ed90afa405c62b8111086a33cc72a8fd51ea2371c285818f1b1e416c74791471bce4d44960501797ae0f547fe91d72166305c5eb8e4f170a405c2be8ee11db225cc7a890610a16371c8eb90b31dca2f5c5948b1721423aac5d890a317e610f473e8e830c763bcc74c8ba50bce42b46e184ad21e615f476c89731ea2179c830850b1b8e2f5c5d88bf3087a39f46e481b70c9e4a2476e906117e610f429489a516d216cc88e8f4f211637d44d092631ce24d6c0354edd9d3e3aec9318ef51f7a23b4474898101661e9c885824500d54a268308bf3087a39f4741863b1de62d9c7138ed5205e3a7c77a8fbd0a52269418c898124b63b7494450f39faa063c8798d81248a3b3c3c88cb716d2364c2949216a1e73a3c8a38de726a24b027c3d05927c32fcc21e8ed917ae15f46918d931b1e3ef46ec84ad2159416e5f9843d1cfa416474f8ed5271a385c9608e5b26a141666c090610a5233043c880071e9e3b3c95a8727189e454a5a3cbf3087a39f4741863b1de63a3c8a38de726a24b0280bcbd717623ff46a1919e9ffb14dc7708ed91ffa3a9c75690171b464aaa80bc5371dc23b647fe8ea71d5a2f5c5f9843d1cfa3a0c31d8ef31cca405c58c8b85162e475c5a390591a0a2ca482d8a3b1dc23ff47538c1717e610f473e90171d46396c70b8ed51d3e3a0c31d8ef31cca401c5eb8ed91d5a393c8178ef50a6e48fc71b8b291a0a2c5c58c91d720b22d1c5c2872327c248947c3915ea0b7474469793e122bd418676c82fb04e63c7a973cee125ce3a627fecffd2726490c80b8b19170a2d7c69c8ed917ae2c5c8eb857d20c22dac696905b022225745ac90591bb22ca45db90f3153e458282dd0611a5a14dc5c28da322b93ff680b8b190a6e2e145eb8b1723ae3ccc4ae8b4720b2))) (q (q (ReplayFast.packedGroup 6 0x15f489a8ee521da467c6e3850b024e25cc7a893e11eee2d3a9f0cf1f21de15f476c89731ea235f47bb8bd7176240bc9f08e77000e3c04924519f9dc22d9489a90ed1dca2e245eb8bb123ae467c85984351caa023c7cd8e451aba43f2722ce450afa3b8476c919f23ae42cc8918f5116ca44d48768f77214943be45488231e35429676d90a49c8b3b945eb8bb11712475c770919f216610d472a808f1f3615f476c8dd922463d445b2913521da3ddc6d98e4521de354482b519f9a862f5c5d883d5233d448e7708b65226a43b45c48ed90afa448c5eb8d3d17620f548cf51239bb2448c69b90fc9d5b3c0482350ed9dca2e245eb8bb1260a2fcc21e8e7d1db215f49f28d05165243b47a889731d5a388c2be8ed921da3d444b98bd717122ec48568d212246376469e8ebca15b4c147288bf3087a39f47568e9f0afa3b8476c90ed1ea225cc9f28e5b17ae40647418f5316ca44d45c48bb1215a3df42ac8d371a5633c47918723115e064c8aa8ecf11ca429a856d1231bb22f5c69e8ebc9c47334c69a91231bb234ec69e8e23215a12b476b808f1f3644948938d5d1fae3fdc37290049daf2e245d883151ca9429e7f5898b1aa647e2756c57d1db243b47a8897320262f5a876d3051ca240bc5f9843d1cfa3b849f28b65226a3b6483093ab21da4c147288bf3087a39f475690a71d5a3b845ac843516ca44d48308bd7260a2fcc21e8e7d27ca396c7288e831ea63b945c48bb122463954366864d1dae3a7c7a78d331bd233c2876cf1f21da3b849828bf3087a39f49f28e5b203239447418f531dca2d9489a87911d3a4f9c799930527ce1e44767901917e610f473e91e327ca2e245eb87f91f0a1b3432690f7258235449378cd3260242ea799ce9f0a52338c7a78f3317ae2ca47728b891762357467c8f9b2156023c6d78f831b723daa799cde919e143b68768ee116ca44d4830852919c62da42f38e98a1db3a7c6a8926f19a64c0465b85e71d314f9e7288bf3087a39f4853c50b024e429a6f4c98b14ea47e2756cb3d1dc22d6421a93051ca240bc9d58b65226a41847728b8917ae2ec45f9843d1cfa39dc72a86cd0c9a3b5c74f852919c6330273bd06117e610f473e8dc7024e39dc6604b3d97124c14690926f0a162cf2772cee116ca44d49828bf3087a39f476c857d1ba23b9462b867b1ea2363c7568dc70a16049c9378b4f27ca39446698e9f0a5237a46604ead8afa3b8476c8ee50cf63d445e98c571ba22d9489a8b8917ae2ec47568db30ff2394c366808f0c9a3e6c76b8e4521de4f9c82b4ead9dca315c5c491230afa3b8476c867b1ea237445b29135260a2fcc21e8e7d1d5a429476d90a71ca12d3e982926f1b1e2fcc21e8bd71db633049d49216a0af2d3c82b50ef9b662e248918d21260a4c0497390ee9c8b36cc62b90fd1b42391487690569daf36cc5c491231a424c145f9843d1cfa2f5c9f291e321ee4f9c9608cd321de4c0495f8ed725cd429e7a78e9ea14b305c62b8b89224634846c7930525ce330429490ef20ad3b6e9828bf3087a39f4770882311523c6c7438de91d3d3ab6699935997e610f473e8e8321fa3d4c6788a7517e610f473e90fd13164f949ac4ee59ba23b845b29135260a3b645eb91d70afa3b948598bc90eb23d447568edb1dc23a642f390a5214e2fcc21e8e7d1b8e142c5d38f331d3e14a47658b689e6749bc5f9843d1daa498c7288e171c4e396c6268f411c5e33c47678cf90f22479490b8b689db70f5476d4ecb800e3d3c7fecf011f7d3d3e5f9843d1cfa40649f28f4f19a54d9e5948bd6982f2fcc21e8e7d182d485e29487a7242d3ab68eb90b317ae049c0e08eda982f338c9808e9f19a63b5470b4ff3998232a47f9530596323b845b28ed9226a4c1476c8ead182d4c1675393051dc22d9489a906117ae4d9c5958b351ffa2e145f9843d1cfa3a0c31d8ed923ae15f49218ecb19fa3ccc697920f146e387c6e186951e7e376485987b50c0a23ac2d98c991922363c7af8b6919824ddc1a18c831aee36049cb8ef72746334c2fe8e1700d6327c76a4f33a6ce3b845b2913516923ccc7fe8ee116ca44d49b38ecb16be2fcc21e8e7d1d0618ec779939b21823c749e3539ba05e4eac67e924320c22f5c5958cc10b663cfc6d18e1e9e673b5478d898b19e14c169828f329e7f3b645eb857d1b861a549388dd89d971e9c2948bd716562fcc21e8cfd1d9642aa9b3cee116ca44d47fe8b1917e63b645eb8b1723ae42bc5a593671ba24c147568ea71e7e2c5c58c8ffd23ae42bc270812d17ae2c94921895d16963b845f9843d1cfa3a0c31d8ef327363d5c8609329245a4b9c3d9879121d63b3c7078a7525f2306c72d8c5122a238dc2bd8e98a6532c5c58c8ffd23ae42bc9cd8bf3087a39f4741863b1de625745eb8b25025a3d5c86092431cca45246709329213640bc8a38e8f18a238bc7678791275633043d3927f262e3ef279fcf3f240649fc8ba8fc9272e0d0a901cb4b1dc23b649828ead1d4e3cfc9218dd117e610f473e8e830c7615f49018bd716963b8476c93051d5a3a9c79f8bf3087a39f4741863b1de639948a48bc1176e2f2478f8e7923be47dc84e84a7258139e65a58ffd1cf243e49978d8117ae2ca492190a317e610f473e902f275641645aa8e9f1b72230c608532fa71a129c9604e7997e610f473e8e830c76) (ReplayFast.packedGroup 6 0x3a0c31d8ef320323e8476c8f1f1b963b8474c82991bd93e865b3831b232244840aa5191863634d45c19162a0f3464483c4ded9af249246f6924496b32d647d08bf3087a39f48ca831b252a3a7c7708e99232a0c6c6e38ee51d4e4c145f9843d1cfa2d9476c8e49237a3b8474c91950636371c7728ea7260a2fcc21e8e7d1aba3b8474c8c991dca3a9c3c98e47065636ec1958ee11dca3a9c9828bf3087a39f45b293e519a633cc89a4d5d9aba3b8474c91951b8e3b947538c9116ca31546e584b7203e181463c91349abb40649f28cd318a215646ae51bd97e610f48ca831b252a40bc7de8ee1174e3a648de8e7d1d0618ec7798e871dc23b947538dcb18aa46f440291951b8e324464c8d7918862f2c6bc8c551c5e1e4c723832b1b752f2e5e58d3705f2346c8a89153190e1c9c80f832b19f64ad45f9843d1cfa3a0c31d8ef31cca375c7ad937a9d0f3a3c8a38de71d0e4b0466a8f412135392680c93e519a631442ac88ed1c7a346c97d913499ab340469b82f91bc93a1e770813b01963a1a6f2cbd7165220145658b19162e475c9a590551bae4c4636590c2a6f71b2c8034d1b9922346a94ad3051daa39449bd92949abb23b471e51bd9dc22d948de9134a5af12dc96b51bda32a0c6c9828bf3087a39f48de8d5d17e610f473e8e830c763bcc6bc8d7b1d1e451c84d8cf9262135769f28e5b19a6451c6bf8d5d213546f67708ed91dca3a9c97d91950636371c5ac8fa119222c645f9843d1cfa3a0c31d8ef31cca2f5c58b91d7252a40bc74f8a93237a31546f2832b0c0a3c0463c915b035e3ef46158da3104633547248b77215e19f45928b87025a3dd4801519597ae2ed48ca912117ad357667c931197ae2ca498890aaa32b3b845b29195226937c618c8df0988731547738ecf1c8e002c1958c4322b54a567708ee51d4e32449828ed524c6394462a8dcb252946560aa8ee11dca3a9c64893051db24bec8ca8ed524c6394462a8d5d252a05545c18d3522c54a567138e9911da0a6494a4d5d9daa385c9828e511af235ec6698d5d19e146563dd815516b23e849828bf3087a39f4741902f1d3e46546758d5d27023fd47a9903319e146567708ee51d4e2d647d08bf3087a39f474f8a9320e240bc76c92fb100a32448ca91bd1bca181463c8e491f7933ae7708ee51d4e2a4c8388ed925f632449828bf3087a39f46758d211db24bec6488b5917e610f473e8e830c763bcc6f28d791af618147478c79228e3ef484d82f91a822f42675d01927ca334c3398cea9c9343f46d18d371c9146f67708ee51d4e4c145f9843d1cfa40649f28cd318a246f28cac155170634d48b14ee59db22f5c2be8bb11dca28ec8ca8b5926ce3b848ca8b59086a3b9451d815517122f5c5d8930517e610f473e8b651b1e2cf482d8ce51caa1fe46e89135232e3a7c840852919823d3c6ae93589e9f4c1476d8f4ea32f3b845b28bd7232a2d645d88ee51476416c6729135031e4c148cb53679ea225cc645505ba32a2cf46c78ee11dca2b2c5c4930516ca416c1f3913526ce418473b8e51271a06bc9608da31c49416e093850b1b8e465459e8d8f1dc22d6421a8ee514762e245eb8bb116ca3f540c7913520c239dc76a905b1c4d418683081270a164c1476d93e6a32b3b845b28ed90afa37648ca875912e642128cacf51226a3b945658b89260a46546a290611db23c7c7728a3b17122f5c5d8930517e610f473e902f1d3e14a46718d4b1b722b4c77a87ad1ca6420c0038ffd27cd352e5f9843d1cfa351474f8ce30a5240bc8308ed91e3e3b9451d8b8917ae2ec49828d4b17e610f473e8d451d3e338c294906121da36f47708ed91e3e42dc7708ed91e3e2604671852920c22f5c3c885b3223a3a7484689a100d6308c8a792511d3225c47ec50b796d2179c74c4d4b9dea258c3d68e532106001c9f38f011f7d46567288ed51c2e396c5eb8b29271a22a40d78f372582063c5ad5083a0c23b848418b689a8b15f476c8dd921da35145eb84ad1762049c50c91951a9642dc3568d0123c943b62be8ee11db2376478f8ee514762e245eb8bb116ca2c5c8768dd1178a2f243ac91351ea23aec6e88bf3087a3b846e38127242e43fc982850b24de001c9f38f0124913aee75d87f91ca61eb40e091ad156214bc7558b290ab53aee7728a3b17122f5c5d893051d76394c0c78c1717ae2e247728a3b17623aec7298963031e2fcc21e921702aa4c1473e8da71aba4e049e39197205e3a7c7de8ef519c6364c4c08cc10f22447488a8fa51342496c87e8bfb20324b1c48b80a71c51305e60b8b47233e2fcc21e8e7d205e3a7c7de8d9320b1467e8778e50a1db15f476c8dd9210a3b8476c8f1f260a2d9489a850b0afa3b644b98f5124de2fcc21e90ed0afa3b644b98f5120c22fcc21e90ef205e3ef46c98e77000e3c0492450ed9ca24f9c8178e771b263ef28cbce51271a06bc9604ebb97e610f490b8ee502aa4c147708dc90f5a3a642f38ebb0f22447488a8fa51342465c73e902f1d3e3ef477a898115a625c480e925b17f5465e8778e509d774c145f9843d1cfa2da46718c171d763a7c6ae93811f7a39447fa8d93221143fe5b490838bce3a62842cd3b1dca28ec5c48bd717623e0c72a8d071a863b5c8429083235a1dec18a90fe9daf341c5d88b891f063b5c1f48915232d3b967708b651db2)) (q (ReplayFast.packedGroup 6 0x46ac7a68e9e996b32d473090ef1dc23b9475393931db22fb40038f01252a3efc78f4beda1de35f45f6935d24de2e0c8778bf3087a39f45eb85291e9a3a7a5f6cee116ca44d2730ced51c2e33c472d8f40a5cf3b847728ea721de4e4c76c800b0f224b9c94a8fbf1e3d4b9e65a8ee11dca3a9c877939324864c145f9843d1cfa3a0c5b28f5319e24b9c89a526fa1de4c147708ee51d4e4e4c5f9843d1cfa49bc94a93e51cc2334c68d8e98a4df43bc982926f1db23c7c5f68ee1196a43bc9828bf3087a39f47418b6527823b646318f1ea7833d4c678833722692fb69ae87911d9e318c730d0ef260a49bc7708ee51d4e490c5f9843d1cfa40649f28e6119a5318e7708ee51d4e3154877930524de4e4c9218bf3087a39f4741863b1de60af47df8f390ada002c5818c3322223a649318ded16ce318c56b8bed0ca532d67708ee51d4e43bc9c99243260a2fcc21e8e7d1d0632d480c8f53278237646c68ee11dca3a9c9e08c5721de4e4c9218dd919223cec5f9843d1cfa4f745b28bd727c63a7c54991349b1b49bc7138e2f1a363a629e0cee11dca312c7534dd98afa3b8476c8dd91e3e4c1465a901919f22f5c5948bf3087a39f47418f5327ba40bc7728ea721de4e4c9218c5724c64f046c68ed91e3e4f042be8dd91a764c1465a901919f22f5c5948d0527ba40bc8778b1917e610f473e8d3327c63a7c8978d231b264eac7de8155160e3c7467a9078a25f498c7708ee51d4e43bc9c99243196e1e4474c8a83235536367138e2f1d9e1e445b48cb71b82348c6c98fbd1d3212b45838f05150636343569021192644bc6dc920aa7834c1465a8cf917ae2ca45f9843d1cfa3a0c7a990ef1aee49bc79183d52781315e9828cb519f22f5c5948bf3087a39f47418f5321de315c6bb926f1e460f549e04c57931239fc1958e47260a32d480c8ee117e610f473e8e831ea64f747728ea721de490c5b28bd71c5e4d7471393e31d3e14a489a4cb59dc23b9475390ef27263b6465a90ef1afa3b847728ea718aa4e4c921800b1606390473f8c571922363c80f8cb719063a6262bd0ef1afa2c0c73f935d1b823b847728ea727ba40bc9c992431b9e4c145f9843d1db22f5c2be8f1f18ae37645db9263196e348c6c98fbd095a33ec5838f05144643c47838e32996b4a547df8f1ea52b43bc6be8ee11dca3a9c9c992431932363c74c92951dc23a648778ee51d4e324462a939324862d94641901f0c0a39049388cb5014a44d294accb70f2216cc7208dbaa4c73b8487785e71d314d767708ee51d4e43bc9c9924326ba3b629eecee11dca3a9c877939324864c1476c8ed51ca2385c6be8e5b27ba43bc9828e511afa3b847728ea718aa498c76a939324863b646998d29252a389c7918f1f1c5e276c5ac53dda7ba37049d48b031cfe4d729d4d0ef1afa3b847728ea718aa4e4c5b2915b185647e44119134a7bb33e45eb93dd1b46375a9aeccc116d2363c9ae4cb5a1de35f47708ee51d4e31549c992431db2002c3c8915b19822da46c78cb51e3d2d66767800b22b543be770930516ca43bc770857d1db23d445ac8dd927520dc49758cf91a6e299440287bb162a34f45b28bd7226a419c82e90551f4222441038f6f197e3fe4204916a9f434ea47708ee51d4e3e842be8ed91ea22d646ec837125d63d9c5b2913520ce33e469b90551bca46444028bd71652341469e8d3b1e3e2c645f9843d1cfa2c5c8eb8e9f1e1e41c42568f0514463cc487a8e95234d43be72890ef22693c3e5f9843d1cfa3a0c31d8ef30ab2191478750559dc23b947538fa10afa3b647a88b591bb24ea41b892eb1ece419c67c919115962f5c5948f1f16322fcc21e8e7d1d0618ec7798b1723ae0be423590711d3e1564322905519ea3a3c8a38de725824d2c86186950d96419282ecee11dca3a9c7d0857d1db23d445ac93a906e24bac7b3906719f246445658bd716523c7c58c8bf3087a39f4741863b1de62c5c8eb905d05f211ac8388e9f0ab2191482a8e8f228e379c9608b8726964c44712505d9db215f47a893a925d634dc4028cf91b46375a833c3d517ad3a566d18e9520ce16ac82e507197e610f473e8e9f20e23b8476c92fb205e3ef42168e9915060c648108e7b1fb53d9e5f9843d1cfa3b845b28bd71b7244d45498e9f112216bc2358f66a5d73b845b2913523224c145f9843d1cfa4bac66990fd27c946469d481550afa3b648c88f50a5d73b8476c8ee51d4e15f47a88b591e3e4c14975912115063a62890cee11dca3a9c8908c511db24bec81793a915962f5c7d08b29260a2fcc21e8e7d1c5e391c19590fd2042478c7c452eb97e610f473e8e831afe35e49754f8990823e2496051219dc245ba9d4c57d1dc23b647a88b591e3e3b94753930517e610f473e8e830c763bcc5b2913525f64ea4890921919f22f5c59483d52155486684d8cf1228e3d4c7478ee11d320a646f651218afa3b647a88bd716b237645db831b22414ea65eb857d1db23d445ac8dd9176e4ea418d9120a7532f5c2be8ed91ea24ea468092191122404a9d4cbd716524ea485585af24333b8476c8ee51d4e2d945eb857d1ea22d646ec913525f63e845db8f1f260a2fcc21e8e7d24323a648908dc721e6368487e50f3a7ca39446698e9f152643ca7d0c57d1dc23b647a88b591bb22f5c5db8ee51d4e4c145f9843d1cfa) (ReplayFast.packedGroup 6 0x2cb47935217a5d2456a596d20b1bb92c5670b863b1af235cc7a98b151c6d318e6498c63203d362e0058de503124eac8244fa1972e4c727b4c4b719263da480f4b519f5a3bcc7329240a5f7303c606908ea5673c3c9594f698fc621ac82450fd96ca1e4487e917f1dc22d946e08a0b0f4e0cdc7b492fb1daa33c467c8e27242a34cc7a38f5b1bae2d4473750fda52a43f46c08b2f209141964408cdea3df3b845d6878523dd2cbe6c78273198143f63c8929521fa09cc82450fda1fa1e4494a8b2f20ca10f473e8e9f1dc23a0c31d87912092363c67a8cc12276318477990c0a0cb3c3c7d68fc717322e7c8e782731d1e33d4779863b1f6a2ed489ecb2907aa1f7a597cee10f224a5490e8fb71d3e18ec73e843d1f5a3f1c8e78d8f04e633046bb92d4a1fb473476a91b51c4e10f473e8791252a43f47708c75243a48546998f47165e2ca4753913d11be230c6498cf51c56412287ed049193633c297dcee118d640bc97d8ee107aa43f4832909b1d063a7c8a3863b243a3bcc74752fb9f624194741913b1d3e18ec90e92fb1e623b846808d47265a3c147538dc31f42230c6498605210e380c6c58797165a414a97dcfbd087a3eb47798e8f239d43f677083d518c2419474f4f699b0249143c98e4706563da46c092451c8e0cac3d38b6521fa4bec3c281df1f62485c8e69310a5f73b846c092451c0a004c723832b188a0cdc3d38dc120ca4bec8e68ed5236a39ec21e826910f6430c7b1913d1f7a4cb4753884125b13da67b487a71b822d947d8906521fa4bea890cd811ab632dc2f388812132361c8cc4c0398063564607908e9da7363c65b4f699ed23b4c84752fb9dc21e9c5058791205e3a7c89d8cf51f423a9c5d68127265a464c7de8d23087a32dc2f38fc6a1fb1e9c5058dc116ca0f5483290fd25f63a9c25b89dd204143f67988ee107aa0cdc6e091cd1daa46d46788e7b087a31840d792171ca2351c7e48cff1cdd41967508d0120c939ee770931b19e2472496052fb9dc23c3c8178e9f265a2d147de9311a36a10f2832cf311cfa3a8421e8d471f5a2e6478250c397fe21ec1a38de29d2b0f1c77050f592563b82798c2d51dc141c64238ee09e1f131c77051d781da3b829a0ca991dc131d60ad8ee0a2ff09347704ec18f7a3b82602cc03180a3faa882c53b2209410e615915aa20b2ffc9e252ad8ce64ab25f3ca3518022f945f38ef31cca49ec8d28673163231346bc8b491ab6002c3c08b0322223f346d191050ada3b84758824d2086445c0dc8c7d0ca63fec6198e371fc636bc58b92c124624ce48d951058f022c0c8828fcd1bea0ecc51a8d571b0a42646cb8ec1233220e47fd8c7d22fe3d2463a9340962f3b843de91cb23924742821cc7516fd46966268d791ab6469462690431af2356c3c98ecf001637948c89098a08747ec56f89f31e9146961e291fb15be27cc1d98de5181a36148228e99222e4ba48248b711b1e307c8d29042a323361460f8f669bcb1b449244f679d9e002c3c98d8f275609fc8cc516b8b9e1b2c7514f559b463d529cecb91273936666808b211b3138c649587bd06fa38c27fcd24b129e407a7d0cc4b26d541567678dd10f2232da9dbcd3117224f8c5ae93b6a0bb3e5c7458b7726fa4f8a68fc98b1a3d419e71b93e5162b118470752eb98164b549f6cd051dc21ef497c9147172e2c9c6f392c127da2e1c837888b20054ea66238bdb17b235e49d89079915241e2783c43d1cfa4f92719c3631d8143c67708a991e4e39d47628ddc99633a247868cb118312ede741863aa41732646f052a59dc224ac952526f99261c5479d4ed9a4de3b6266dccdb1db14a469488ed89f8f3f1c76c52f1a5e23b62947d28f1db13bc67788ed8a37f46fc76c4f519ea23b628e0d1c11db145668ac865299eb363c64b84db231141e6411903aa7571954623915aa25f35c45b853e39a622e448b352b98d2a34f495c53dd9802424a7f9cfbf1afa2c0c73f8ff2a6bb3b843de91471e6e379c9ae909aa07f356c626903e98af3a247e153db9ed23b4c9c693daa6274c4c1968ecf260936366d193e896bb2d748b34dd99b0605146604b5d96ba457a631c7e310d642627f8ce21167d2cde6fa908b166e397c2a58ff0a78330ac8ad535da6964b026f9c61319813fbe6608df31fdd3c2e8a38de726623c2a5b8cc4716e1375613f8dd498ff320463f90d2a52b179c17d8b689f933b8454c8fc8a2c33b840ad8b8322c14b5672d8ee102b64b525f6ce83228e18ec72d92d59de64b52730cee115322e146978a3720be2f248b34f4d9aee045c65b4d49982a304c6a44bd797f22fd4849526f9b9e2cec5a08cdb22860be466750199af24cfc65ac3ed22b547165a08b3b1b9e3b6466d84eb05f23edc8e291d0a60b2f645ed903a9e3f3edc7a95263a7923a6266dcd0119b54b9e6ab8d55199d380651f88c31eb238040354bf397e64b747864be3a28e4d445f153939f6a18ea8ddce8f1f6a46ea921c67f27923a62877cef31dc2056c72d8e8f270238da707cee11532383a9cecd2504064e72772cc0b1e6e2c843de8da324cd3b867708ed91dca3a9c877924327264b9c72092631e3e32449828ee11dca312c7535305a03e12dc74c52639dc23b947539263260a2a0c74c5305a60a32d480c8e5125ce49bc5c18ee11dca3a9c877924317e610f473e8bd71d32))))) (q (q (q (ReplayFast.packedGroup 6 0x3b049d0534b9d824d2a9c1cec1270538fe7608e3e9e4340bc7608f20a39347247705387a70e3b828e5cec123954b7e76092dea7d34d049f451e1a3c23b82754cec11d514dc69b88ee09e3b31d478e52e5a6824b92977d07125dd4a7694e8ee0a5974b2c77052a7a54e3b825b1cb631dc141a68348ee098c331847705269a1ea49a2919d3412465495692a8ee0a4cf3b0493352aba6824aaa95bd2b71dc14af695e8ee0a5434d0495052d1a5a23b82904cc75241130e663a8f1ca0a7414c77051e9a3d23b828a6d1eb1dc1464e8c98ee0a0bf417c7704fb19f624e3275cceb9205d2f267de902e99934d046644f5fa6823d7a89dd13b27193f2e7e5938c9f833f047704ef59dea40ba65fce9f2719339e74a8ce69eb745fc7ad51b79e1e46da83ad0751dc141fe83f8ee0a0df41bc77051ffa71a47fc7704b5b9d822d6a7c7cc751f1d2d167878b44a2f331d48bc517798ea45da8b3d34122cd45969a09164a0073b04801516398ea458a7fbce951fed457e9a0915ea2bb4d048ae4f059e623c126ebd17f1bad3dbe74a8f6ea3af475c65f4ccba3ae332a7ead0f51fa93e0e87a8f829c4b3b047124f259e1e119a66cd1d719b1395687a8e549ca743d47294f359d823cd2716cec11c59335e7988e831f6e3a8466b8d01077230645e48f2496af4d047708b5716a645948b3811f253946567708e83252a14a43d391949bcb43d49a08ee1170a34e46838e5503360c548af906f1a2a2c748c94cc38bce330c9254ead8372179c9218d7d1d5a3792679ccf31d11477690c91dc99e73b8487a8c9126aa325c5e08c99170233cc7868973263e322c6ee8ec316762d048a690f51dc24e345e08c9919224d5464b8cf31e1a25cc5c08c8b1bba3b0c98f8daf24c630e45cf91bb1e5e077c89d8fcb1d4210b40d083190ab24ab475a8fe0a29b401c7328ef30c760f547da4cf3a71a3cc49318c9126aa325c6798ddf229a3d8c6208ca71b820cdc3d38b311f6249347db8e9f0c763a847798d4719fe3a3c74392f8994f329c5ed8bd91ec6498c8a68c9126aa32646798f271bba32946518b8125023bcc7478c1d14ea3a1a60ed1f913164d449f64e879816129c9ae4c419d82329c5ed8bd91ec6498c8a68c9919e63c9c6ee8c9126aa32946518c411702490c2948e8725023bcc74791471bce4b0460e934b1b4230fc79b4c1d8a522f6c5ec90c121364424003898b14ea307261fcc0b27d94a069a09281187e30f400385b31e0244f477f8d7d16e222a48cc8c1f18394a068848d211afa3bfc4798cc8994f3b84931914d1ec639ac6538c9919e63c9c6ee8c9126aa325c7858d49248e3a3c60d863b1f6a0f5489e923d140606bc8fb91c916ed3d8e6488ba926a9329e931914d193233cc7938ddd19224d546528ca3194e0b7c4b787911ec63c2c9408f0b0a52442489e8ce91afa48f477f8fed21dd4a0694087a71976442489e8dc71aee35f477f90ee9fdb142c5b34f63a71a3b84931879119224d5464b8ca519463d8c7f68d691a0644243d38b311f622ca48294feda71a3d8c3c8862312de0b7c931914d193233cc7938ddd192e32449aa8b89194a328c6538b8125021e9c65d8fed221244f46e38e5f1aee35f477f8bd321de36e40358be3083649927b1d2630f22326c8a68c9919e63c9c6ee8c9126aa32946518c411702490c2949109227a33a46be923d1dfe3a1c975935d1ec643ba743c0e71be14a069c68ee119e6377c64b8c9126aa2cc49268e9f25023a828a6cca5194630e44f18f6513e6492c3c98ecf1d661e4464d9121183e453289ed341171204444798da322c92e669a0910919d235f47c08eff11e648fa679d26319224d5464b8ca5194630e45c091b519e646ee8e78b9f175246ea5cfcf0f173e2e6489e4b31a71a3b8489d8b311f9533ce4f18d8113e6492c767879121fa14a48844f6593e648346c087a71ec9357687a8b89086a23cc72a51bd98ea2e3c2858d2d22ed39267708703028a46567db8b31a65a3a82870c791000e444486d8cbd1d22438295ccee11b9e43c4905802725713c6e7708b4b02de414c67c8cfd23a1323e6479096a39b0af4826514599f233f48a250398aa2270c81c4e4d992239326f7c87b1bdd331e7708d3f19f21e144488cc697533b845d68b890a16343a68ccd151a322ea25e9d0f51f062f4c7294ed59ea6389a9edd3851dc1394645789a526d940be817938ca63b3b8459483d520a633f498e538da71a39449ed8ed51e364732737cd731c19473672891cd1b46383a988d31116c93db663a8f1ca39b3b5472891cd1eda4d045c28e6f1b46459a7b6d3411ca22e146d1915c97533b8463a8ba9174a3db283dcc751dc2341483d8b3120ea2e947c7820f175241ba737cee1023e2e146828d391cde2c9c8378cfd02222f1c83d8b31175241d278dcc491a5e34b46788e2704524c4a728cf1b1ca1404e5298dba9e374e3409d80cb1e354e369c692c11b46404c760938d2582368c5908ed51c2e396c9338ea29cdf25747374dcba682457469890ab226943ce77e8f3aa0273b047708b87164234145cb8cfd20a6400c5d5888b20dd4d8e85591349fb7039c3228fda973741c473e8fb3087a3eb45cd8b9f26c542ae73a8b64a4332cec5a091b29f1331bc5499020a5b33da47da4f638a163a3a7f2cee11fca44ea9eecc9327b9430e70c8ee0a623) (q (ReplayFast.packedGroup 6 0x4dec6bc9367187a3fb4931924516e337b43c98f399c8e0cac6dd537ba6f648747478ef30c7639ac9b38c551e7235ac6be8d7b1e1a2dc47da8e8917424e369a7938c96e33ce46be92dd1e193ce679c8ff516e13ce6931878526f648747478ef30c763a0c9b38fed18aa3ed425b8c931e724d9c9bd921d1d1e3bcc31d8fb51926498c25b8e6b1fda331c74488c310464a7c501818923ed3ce67868c431e72407c7e386051312363c9548e7f1b861b146608ea11b82351c6808f0496e34d9c5f98c43176a498c7f68c55173e12dc926901f1e7218144c48fc71cfe363c9548cc1014a3a227fad36717e6324c62192631fda315425b8f39203e3f1c7208cf51d114d9e9aa93671afa39229b3d3671f5a46d47fa935517523a247048b7126ce4d5460a8cf3256a30625b8cb711152368c4118a0318263d0c7328e6b25823bcc7c0927d228a18ec6948e831bae21a42358ea11e1a3d9472c4c15960639fc9b391b526aa3a247048c15236a4f248f78e491a464b3260acb031cfe4d9c8da93551d1238245d4937b182a3fc47478ef30c763a0c9e4932d1c9233ac7504c15982a1e049aa8ba9188e3fd462c8c131cca39ac7798d5b0c762f5c8488bdb242d3fc60058d491d9e1e049aa8c471a823922609cb7723ee38b47a186cb1d4a334260ac8231d1144268848c1518263fc2884cb77181e30347f85217a6aa4d9c724932d1d063a846c991b525d24f247fa921700162c0c6fe8d49248e39fc27f9108a42f3a0c9aa932d1d424d9c8da93c9188e3fd497492171f7e06247e28cf32312250c74451899b2646248cd92470bd216cc8844e499e5e3c32884cceb221239247c553679fea4d547448da3104622a470e8f4325814a462b0846d252135069f59374a067496470e4ff5835e3a22675cd930f4e44227bace8f0c763bca857cbdb17b235e409d80cb1c1a3acc81e4f0f8da219549484b1ba6223c3c58d4ec99b223b2266accf91a6e374e2358f5aa6f74dec6058dd326f6302c6d080cb26b94dee97c8b2719fa1e1482952b59a8647ba643c63b17973bcc7324e2b9186324c46f8c431c562da47e385b309b649c2621c49324c52cbe76787911c8e2cbc825929524c549963f1886b1f8d397e6258c3d1b0238bc7678e4706563da49314f3b8926324c79d901f0c962a0c9389098a75702cc5cd4ff397b62f646608ff3000e16cc0e3911d21b23c0467993ab25520624611903c9fe71b447f94d039016498a7f6cefd02f6025494891b4a46f0f5491b513d9a6a0c6c8be4c3d8532498a61fd1d5236a3c345c38d311ec64e7c8b3846123a12c5684d91471cb633c46908d79162a3d4c9cf91d0983b0684931528196922cd473e8e831b3a4f947a98e5b1e6e329473d8bab27d9329623d93150aa20f14653898b23cd2c5e5908b971a0a2e1c801888b175641ba98dccfd20a61e1465f4b1f969a2c7c58e85591f6e18ec65f8e7d087a3bcc732914904d22c6491892c1263648647a98fad170a34bc7e491b31cc228dc7af9310969b15647db863b1de639948a489c304d22c6473d8b4d0ab232fc73e843d04d23edc31d8ef31cca2c5c8298b21164e4b0490288231d112d367a98b4d16422c9c9188e87a5823f248d94b4da292270c58c90531a2633e467e9231169a474258bc5591f6e18ec7798e652292270c58c8cf919fa48c46d18b169663361c6ad8d811b1e46627d0cd391ea63e82653c55925c53d966c98f64a4a7202c9294f19a3761e449318b3b1682473c6ef8c41248627cc2499355237a39ac7478ef30c763a0c7db878523de4cb46918ea10f4e3c646c1922b1dbd31063c890fd0a522da27b1cf0d1fc343c4013920aa377498c67a85e71f8d33fe14c915097a33b7c7d6939d18af07e44799310a73b2e147de92c123924e746898cfd16ba47427ded149213a3f249508a3723654e7659090529dbf475490c91c92581404691e923f1f013d568da8fad0ce62e245d68f55175a34ec5e08d431f8a41fc8f793231e1a27cc3398c452496370c7448ecf0f221e4c7019089210e31ac3398c450bce36046619295196e0c6405990111dbe3f2a7aacde1262233cc21a8e551b8e25cc7868d81241a363c3c98ecf1d66466c3c88cc1196e44846448c250f864c146ac847b20714c8e5d68b891a0a4c7c4b98b1d1caa0c54837526b9a7e25cc3ac8ff6a71b34fc3c28cc7112247548c98bb318313f967f2938c9d833b042ac8b4b1d9e23947238d7f2626354c9608feb1b462c845f8926b1b724ed28f5cee11a024c8c8f5517fa2fe3d529a0d341273943d66cc8ee0a50b31d49424e319c623b829dbd341276d41769a0905ca7c74d049f14d8da68236325aed34116b93b5e87a8ed6a5a73b04969509fa682427a817d02f1f7a23c462b4fbd9f7a3a2421e517d98ea45f274ace9517a1322e87a8c8aa47f4d0491f4b3398ea2cca7e1cfc3205d3cc67988cfea5934b247704ec5a6823b129dcd3b91dc1439e873938ca5874b0c7704f479e8e3b8290ed21d1dc148de91b8ee0a423484477051dba3b63b82797cf2f1dc14b7696e8ee0a63f4c7c770532da65a3b8270cce191dc1485690a8ee0a67345fc99c4efb9df63b825a6d3411d822d329c2d3851dc13d0e7608f42a6074c0c770538198ea4e02727d0f51c9d4f5663a93d4a00331d48005357a2fe4d5a9b0d36127194e7e9a0939ea743) (ReplayFast.packedGroup 6 0x2e1c7a2cd0520de222c80151f9976e45225f1cbe323f22d247a2902b22923994454923c97c747e45a48f4517c648cc7ce898b1f2148ce5a48f45246635243c88f591cfa10f45f18b3b236a4ae47868b851f5a47e460c931117863e4464d8e58a46747e47ac8e7d087a2cec8da8be325723c347bd8b85205645247d68b2b19fa368c82f8dc30d2a30649888cf325522f0c91987931f224c547354f9d946e4b425e1cd2f146e3d7a7accea320552f8e6d18be29d473a0c31d8ef31cca45225f1d1f916923d148158b3b1c1e2f8c6e88ea31cfa10f48da8fad1ec645247938e651de63e0431d83751f6a3d647da91b51ec637445e1923311e63e747e28e6b1cbe352467a4f59a62237740fc8519022e4d547ac82bd1972089a751d02b229239947798e830c752f8e8fc8b491e8a4a844c58f909bcf045c7fd51f9a05645247328ef30c763a0c73e8e8908793d066238d7913c63ea26b3cfed17e52ede5db8e64a1cb2fd45fc8d5b1c8e43946b38fa89c232fdc5fa8e109ecf301481a903d17e2354c7f54eb595563b9c75a9030a72b31647b39394a6bb396c9f64bb7976e3bca9f6d3ed1e824d728a3cea1197d4d769ae914723f204ec9f65147a28e379c5f18b491d46451c9a5909a97c72f8c96051cf957238247534be381964fb278ed0ab1de2158489a53eda7da4d7478e8e7d087a3a246ce8be2975733f48294fb99f7249c29f6d3ed14ea3c7473e8e8908794fb678e8e7d087a3a244c591f8a6bb451c6f392c121364d748e48c0b17564fb291cce7d087a14a47444f1d9e3a48e48e7913b250232fc8a38f3721364e1c5f191349dcb34fc91b4f379e6e44d2940d1471bce318484d92811dca0cb49605281a1864be28e7d239239e44d2772cee51dc1473e8a391cf23f24a047858cbf239e47e47418da118c24d5c7a985231cf54a064c5909aa39f302c53a84a726b93c2e78e8f0b182a473c6058a7526b9473e8a391f9239e262c84d51cfa5f2451c6f38f0b1e3a305496091cf24723eb421e9303250148e68a39239262648e47418da1270a36847608f1d228e379c7858c1526ba4b04605916b23922c5c97c5385997e4e147a993511cf54c4e84d8a75131647e273dcda10f0a39ea760d2391e3a2f8c89d9147170e4e1c84d8f37197e430c9c18ea29e6f22bc4c58f0b262a31148a38de71e6e3b048fc5387a6964e1c75151cda39a407a60ac2690ce631149d99104a4733c7474191471bce48e47a98c151e6e4c4c9608da31642499a912cda3005a4b7c9128ef4a62747e479b8f0b228e09a46278bfd2626426c67c867310f64f7c43d867317fa313c1348e89087a4ecc8828de3227636e422384c11b463bd49f880bf1712393c95291f5078a2c6c5ea934925dd2f565ea8ee096372ca41ea8b1aa7bf32fc7f293df1bc6004c70293ad23ea34846e990aaa7bf3a2421e8db90e961c5477a93f117121eb49344c15982a302c97c8cfd164e414c785867309ee313c13483d50f0a4f7a60acc0b182a3c2c60592f919fa2c9c8298ca50f0a32fa60ace7b17564fb2669cb8925494cf633984f7189e09a48f381a11c7a0f1461392e2a7bf44ec65f8bff27bd48e678e8f0b2472302c97c8b2719fa4e148298ca50f0a32fa91ccf37228e379c785938526264e849605313989e4c4a9c2d14721364e147e48f369e3b3c7491c933d19a63c7460592f919fa2c9c90a905299a7334c9f2913504524e127f0cfe121554cf68a38de725823c7460592f919fa2c9c829921519a63c7460592f9228e4f942309239226a4cf484d8c15164e3a0c98d870326e23b548554c159e3a302c97c8cfd164e305465f878520a5305691c8c151e163c7460592f9164e3a0c7d091471f9e14ec114909b1c4e3c7460a8c0b25f233f4593905310c6368c82f4e279a4e389c9c291349c4f3d4c713931d1e8d3f3e8a38de71e164b0499e909b02de3f3c91c8f1d18164be48a38de725823a2421e8c15164e3c847858f1d18164be45b8923919fa2c9c8298daf23ce0c640398fdd096a11ec8714fcfa28e379c9608f1d18164be467e8b271d0618ec8338cd3242a414a91ccf1d1316451c6f3909b267a4b042918f1ca6af451c84d8c0b25f22d2c9ab8b8524721004972533d9e3a302c97c9303267a3f3a98ecbff0c8a36bc0098eaf1616380c3c490cb170634cc8b192cb1b8e2e0471a8987024a36d260ad13b1e3a3a0c60a931d228e379c78e8c0b25f244ec60a909b270e148c960531d981644d49c28f5326394e168a3909b18164be467e8b27169634bc91c8b851cc23d7c9884c159e3a451c6f38c1522763a0c78e8c0b25f24c749c28f52982b08a49604f1da28e379c79b8f1d2582368c8e54c738e461c0c7f54faf98e63eba78ed1f9065a3c729b1d31122694a964b192a51c9e0e249b1529f92c64a927e7d3e519a53c8e89a8c5727e13c7679b914721363c746698fc927c93c768fc8e8326ba2ff48a3909b1e6e3f247a98f1d1e463f3c6e3929f1a6645846d28cf91eb63054785887b189236cc6e091cf0a7644148a08df11616004c72c8eaf1f5a3dac9b082e3205d305689d8b2907aa3d1a94fd21d197d3f3e7e48f531f9e389a5b8d1471bce4b047858e830c76302c2a8841325f2426c99e906719a53f3e699917c9cd339a464c8fce9dab34d46988ed49fdb4d9c9bd8c3d1fda498c5b8920c9feb))) (q (ReplayFast.packedGroup 6 0x4d549328c4318ca3c4c9268fad1de618ec6d98e5915064ddc4c48e7f252a37048004f259d122d149aa92b324ca310c6e78c651e2649347d68c191cb22ed40e08f25174249946c78b4526aa310c6328f13249a36cc461918f09b64d3c67a90cb186e443472091131cda4ddc6da8c8311463f4c7154f25896e4ddc3028cb11b862ca479252659e264b747864c65a36a2d149aa8f13251a4b7478652b39e262ca42d78bb525652d169f68b351ace4dec91e8f13024e2ec43fc925717a63e0c0fc9311168a3eb26b3cb351de618ec7418f1324c6359c5da923d18ca3c4c5f98d8124c627cc0e08b351de618ec62892651c923c4c5f9926313e6391c9064e49865639243c98d1b1e763f1c54192d7249a40846dc91b698cb4d5409387f9265a2e4c7508f831ba2041c7448f651e1939264f9920ca54f3d8c8da4b359e262cd49aa91ef1a3a4a9a860cb2f22a52cd69f68b351e26318490e90c11d1e392478992d7176a3192724d3ed19262cd490e8e8f1e26318486092d798a230f4931926525ad2cd678992dd1e19426e8a48ce1213a426c59a90e91d493c4e78993551c92318c7899355024e2eb49b392631a0e48f469c8d5d231a3c347ce89f319ae07e474493111f5a2cec5a091bd1cd646cc91592c116420df492a4cd79e264d9c91e9355175a049c6f2518d971234c4083915f033639527cecf1326aa4cb4779863b1d063a847da8d931f3a3c4c9b3923d26aa049c5d6918d1ba237928c6d2631c8e48347899355265a3bcc31d8e831d423ed49b3923d024e2eb48c68fc7237a179c0dc8e6b19ae071c6f281f91d1245ec60c8b3b1682477490c8ad72456435c9d592c099af3c4c9aa93671de618ec7da932d1d063a848c690db1b66335a7cec0071f3a440c779863b24c6465474451039f8e33cc9844f9d9f3a3f1c17d8e88a31b364c9318cf30d8a4aa48c685b322063b4465d87a71d113c4e9318db3189612dc7898f0d1fda310c9328b811de618ec7da8c93203e0cac4c48e4121b639fc66b8cf51d11335e779863b24c63f1c2f3906516d240446e08cd70f4e3a22800c7a719ad41963a88f4d1aee1d0c6b2906497033c4c6318f0c9e2734fc4488f1317021e148c94f13a4c63c4c14c9001243a39aa800d2631e260a649bd9001247a3b144488d3f198e1e148c98bb326223eb48ea8e8914ea262c9205001a7da40047474f13a7da3c4c7d893ed1e264dec4488d3f1b9e3fd4747923d1a623d8c74491b50f0a464c5bd8e6b16822cec90c922b2582368c9b84fb19f624dec91e8b851a62368c8b34fb1a0023a3a7fac891170634d48bb4f13a6ba312c9318f131c0a49749228ff51ad635fc7d8938d1f62498c7898e05248a35fc6e78f63236a4e4c5d09263096e312c6e8901f0c0a380c6d98f131c0a49146bf8fb11b9e3d8c8da91c51d1235ac6b4925d1fea466c4f18e3d112234fc7418fb51d424d3c46185cb1f8e44046e08e01166d44068808db31ede37348858db117d6475c6a68daf17fe1e5a9c9c63b1de6399466391d4a71b404491f8e65271a4e4c71b4e01844238027d8d35d1896498c7898e05248a35fc6b58ff51c2e3d4c91e8fb51cca4e365d0938d1d113c4e93184b71896262480f8f13077e3a228cdd35d1a6234ac77f8e36999323cc66451cd98961e4c7238e0524e20cac8e64c63a7da4d747f69263243a3a3c6c089f3241a31147678e470f220cac631919b1b86498c4f9920d1b023a245978f591b823ec28cdd3e522763da49aa81271996466a631d3ed24c6487474789f3241a391c1958ecf188a36046d98c631a924b649aa932d1d423d647444d49a6ba3fb470b863b1ea63bcc6a44ccb89b63a227acc7a7165d35269f6921d24c635247478f59024e4d549228c5124ca1e1493187931d9e391c938879106563f1c2f38a8316d240846e08db913c6330c6d88cca9eb34fb490e8e8f24c635243c28f5927da487474792631a9249148f78d231d9e391c3c8919b19e63e748c54f59a6aa499462892450f2649c47e385e715063d628cdd1ef1a462eb49318fc70bce32dc6e88de498c74d749318e83197e18ec7f68ef327ca399463193ed1de6498c6798d8f1f3a466c3c98f911b8e124c4f993551d1e2e4c69691769f233bcc7c8921d248a2d9a631cfc70bce3524631905526ba4fb46318e830c763bcc9318fc7243a3a3c3c28fed27ca35242f39265150631447ac8f91266d41569aa8bad23de348c6a18c1923ba3e4482a8de49eb33b3c7238791065632dc80f8d231702464a631d35d27da3a0c31d8ef324c63f1c90e8e8f1fda4f946a4812717464d549328a8318a24cdc7c887931c8e0cac631901f227631965cf924ca66f4fb4741863b1de63a3c6288a831cca477460c933718c2493480f8e8906563e5c6325337a6ba46d42f38fed27ca3a0c31d913b13c648346228793078a3b3c72392590f220cac7b493551d1207e47bd9295247e32dc19b8e371aca4cda6a4d3ed1b8e124c4f993551d1e2e4c69691769f234fb490e91fd1d1d3e761398e889f633a84782cd0103be351c78253b19d9e4ec49398fb1169932068a98c8122ad40f65ec8bdb20793d162b68c471ae233da82fc529252933de5818fcd001644446fe81b90ea232f4748903c972f2e1c5918b9719ee1b2c82f8bcf1e8948ce5a48b971b46280c0d791f716ee33dc591905f179e) (q (ReplayFast.packedGroup 6 0x311460e8d811c7e4fb49ae90fd1e1a46ac7798e8f1b0230749f1935518ae48fc71b925d1a7a3a2271fcfad23ba4ab469e8e8896df16944b890d69a7b14a459750fda7c64d544b9918ca5534d749f68bbd23564f8c9aa8e17168a3bcc74792a91e3e498c78689f31b0248347678791169a43f42948e88a1fb3edc7a98c571d123eb46ef90fca50b44240c78b251c4a2d6c94252a99de64f8c9aa8b451c9e4aa47418fb719863eca954d2a926ba385c7a9923f1c6e3bcc69e93e326aa2e245b7811f062a457c72a8d13174e414a69ece8926ba4fb469e8f0d16ca3c9c8d58e8f1ae6385c7a993e326aa393c5de8e3f1b9210d472c93111bba3d944f9888125861d0c683905113023ae271fd3ed26ba385c7a98d3923563a3c9f1935517122d147ea8e551b8e38fc5978f592772370429483e9197e3c1475052a9973e3eb2661d3ed23563a3c60e8c45177a498c4f189710b4a3c7c7868d812496330c3c98ecf1f8e1e446798d8f25522d3489087030c2630946ac4f1fa7c64d544b98ee49a7b4f8c9aa8973191634f498850c1983a360429490c09f13111c6f151aba7c64d545d691ab1a2a4f8c9aa850b242a464a5a6d26316d233042f38d8f1f8d46ae9f193550a1645f2683cbbd1e02391c6228e3f1af24c6271fd35d0c76497471b93e326aa385c7a9923f020e498c9068f0ca0333c0472390189daf4f8c9aa89731dc934f69f1935512e634ec69e92c90eb23b5a82ecee7255a426a7bad35d1c2e18ec7a98ef31c6e3f247328e0f1c8728dc80352f7a5e237b46bc8fc71a3649129f1d35d24c64f8c4f192f7096e390c7868c4b25e2385c5a28e891eea399482e935d1eea3994744926327c6278c71f92f71a0e12dc7218c4b25e2385c5a28bb516520f545cf91b523562d3471e8e471a360cac7e38f891bda3c7a82ecfcb1f6a2a4c810832b1c8e38f49568f410e4e47747a992a720b92d365a28b4d20a633e484d4f759d124f8c97b8d0724c612dc72192f1168a3bcc31d8fb71f6a2a4c5da8b2920422e7c19591b51c8e46ac7a0923ca7c73a249f69263096e4bdc9788b4527c63a3c779863b1f6e2a4c8108e411f6a2ed4735914920562c6471f8d071c862ca41ea8b9f236a3eb48d5923d11523dd48bd8823035e48cc9828ccf239244227bad3ed27c63a3c779863b1f6a498c25b92f725e22d147db8a93204218147418fc719e631e48f48ea0a3573c3469c8b851ec641bc08f909ea7c7390c89e8f0c9c7f4bdc71f8e88a5ef498c7218f0d168a371c4058ee51f9538fe9f69263096e390c78692f11c7e2a4c810832b1c8e3ee497b8f0d27c6484473553e3a7da3c348bb8e8f1b46280c53a8d1f131648f49f19241254d4bde7da863b1de644f47474e3fa7da498c25b8e431e1a4bc45a28cbf1f6e3f2c31d8ef31cca45dc7478fb91c8e0cac81087b91f6638fc68f4fb99afe4912846d08d1f7137ae6f58cb69c873a247218ba127da310c97892f723564b5c7ba4e4397424bdc9f68da71886312c9789263096e46ac31d92d51aee22043a88e4316d21d0c3c8800721c2446486d8bf11ff546ae5a28fb723563ed297bcb450a523f2c65f87a723d23a82721cc4b25e2498c7e384b719e6363c80f8e43198146ae9218bbd24c612dc8d5926325ee12dc6259243177a33cc80f86051312421c9388eaf1cfe2da464490df15263a2286fcfd91b12250c74451ab9f8e179c5b48791000e39048d58f0121be40847cb8e8b1f7e2a4c2608f4aa5ef498c9218bbd1926055c8ce8fc71b1e4bdc0ab87910b66390474e8e33204232147ec52f796d2322464190210c0a262471992f6a5af498c6c092d7248a32447678fc70f223972961c1f925854a163659006977b3a24637d29104e60bec7e34e09a5224ba478791b49ee7385c9ae4be397c63dca948d2911d0638246378e889c134d7494892f126aa3c344b991b5166a4f947048e88a5233c3494892f126aa2eb47d692f126aa25cc6e88c8b262234ec9914b35a1e246345d7920aa5234d7497893551e1a374470b8e8925222cd497893551e1a3a249488bbd1cca48f44b98bad23192ef69f68b451d1231bc7db929125e24d548ee9219177a3c3497893551ba234e49914bbda47a2eec9608c1517523a3a59acb351f6a3d4c69c932297774fb44d28bbb177a4c44786928517363a3c0928c1d0ab231143398e3d0f26391c8458df5096a4ed47258dc119b63a8259ad2f126aa25cc7724c6fa6ba4bc49aa8b8925223c346e88e171ea634c46d19166a5e34bc474451779a6a2e0c18d9176a5e34bc463791b4968b2d149aa8e89166a4bc46324b35968a4d5459a8c4324c92cd659a8ef30c763a0c78992b3040e3ecc6dc8b4526aa40745a293551c8249346498c911f764122926ce410c4618149268b351de618ec7418f132566081c7d98e8918f241244c08fbb24b61e9c5f9501da042036c9314fbb966a3bcc31d8e831e264acc1038fb31d1226045a29355106a089c6ff860521120cac1458db917f63eec80e8285014e19ac2748f97258232e470e8c891cb23eb2926cf13166a3bcc31d8e8323d23a82959d2b3249a3eb49888f25166a359c9bd923d170a04446d19164a49b3a2459a8ef30c763a0c7928f1325863a849598bc11f8a2d149aa92651886319492687a724c62a0c94a8e4326ed3c969598f2517823f1459a8e89168a) (ReplayFast.packedGroup 6 0x40c40b78bd0987b3f2472192a0983b4fb46b28ba91cd630747d691dd16822cec5a28e8f1de618ec7db924325522eb49318de5063237447448f19134a14a474e90311ed648ac0b78daf17a1307662b8bad1bc93a2e2708e8a9acb4d746b28e17168a30747db8f53187a4d545c9918325ee3c3469881071b46459a8c1d35d1aca385c5a28c1d1f6e3d4c61e93551a72460c9ae8b1f168a30747db863b1aca385c7a98e89255236048fe83c51d9e391c5978f290f22282c67a904b166a38dc6d18e0ea3073c340839322a18f3acc81e4b35a0ca498a58fd35d187a4d545a28c1d1f6e18ec7798e651aca385c7a991dd236a2c7c97b8b34963f4d745a28c1d1f6e18ec6b28e171ea630f49aa8ef31cca47747d68c57247e38dc6b991b51d124aa458f8793078a3b3c72392591e52431c59a828d1ef62cbc67a833711c2412c8c187431bcd2c7e9ae8b45183a3edc31d8d651c2e3d4c61e93551de639948ee8fad18ae48fc92e8e369d1711848034c3da6ba2d1460e8fb70c763bcc7328d651c2e3d4c74492a925e230f4628936b0656391c92e8e371c1e3a2c9ae92a918a230f49788e8926d60cac7238b45183a3edc31d8ef31cca359470b8f530ce64c548fd8e3d163e4c0c61f4e8b9d163e5c7ba937d1a3e426a999c9a5085a172c9994c1d983a3a249548c4519324ab47738ddf1e1a4a44941935519264dac19586051d163e5c6fa926313c643948478c091db24d746228ba1255232646ef928326aa3a2460e9263248a35ac9a789e31c7a1c9c956929126d60cac7cb8e8b24ba35948da8c191972399482e8b77172e401c7e485cf1dfe4ce471b4cb9a47a3d8c8084ddf983a48349315283988a307464c92ad24ba359478692831e1a377c7d68bad12e6322c9888d3b0eb24c8a941d1b523ba399491e8107202132669548eb11d1226946b287931d9e391c08c8623065632649aa928319724d749418e47096a1e4c7448d65255246449418e47065632649aa8c451d12359486087931aca2f7c8c685592065430696090c1249e2d0459d8e47065632649aa8793183a3a246b2855915564bec92c91dd22862d447328ccf1dfe192470792a11f02041c6b98d3d1e1943068608bbb231a48f25ddd2a91cca2eec8ee51919d064f9431d8ef31cca477490c8e51232132e68da8fad175a3c9c65c8f0d252233cc4b98c8b262237749648759122e260472c8dc300d63d5445792fb24b23ffa65ccc1d1d12360469e4b359e1a25cc59a5191a5824c0c8ea518d9c8e0cac64c9355188a3a248608f0d12e62eb48c652839c8e0cac64c93551c0a004c3c98df5188a4aa474489a51aca2ffc60a87270d1e378c70892fb24b24304053908f1e1a30246798ed9a38e3b6475082e3250533ce9ae8f0d12e62e248da8fad175a2cd464593e526223ecc3ac87ad1ca9326695492f124f140ce97d9032a78349643c093c0a50b2c648a4902b2509333697d8ccc9acb359497b8d79189a356c64c8e0918b21e4c767800b1b163efc84c8cf31b1e46446664c99a41a498a666cbd7199a424297bc9f324c535966bc8c4d1c124aa45a28f0d24c6359467989e325ee4d544b9931f1b5e32647728cb91d9e4ec49228c810d8a365c63d8be51d2e3f8c6188c011cae062481e4cb997b62f6483c8e8899333c3497b9355263e2eb44b98d6519e62f0464c92631af2313462c8d5b1972077c7a0879317ae496484792fb191633346ee8d971f963b0a97bd263187a4bda65ccf0d175a25cc6b28bc1168a3edc31d8ef31cca47747d68c8b262135969ae8d651f8e498c6bc8c4d1c1231646ad92a9168a278c924856d037237b40058781076637f463e8c1d1d9e44446668cb91f6e320465e908f0c764c5470693b117ce40f428c8e889acb4d747e392631e1a35e47048b451aca278c924856d037237b43c08b03076630f463e8c1d1f5e3f349aa8cb919be3edc31d8e371a563a2498f8daf2552172c411851904422d4474d917b1b8249aa7e5cea1238d4aa65a292a91f963c7c9f68e3f23562d149548fb70c763bcc7478d791ab63824623926313c627cc8a88dd51a0e37b43c9800721322d3459891911d12280c3d38d589e3f3c7c78652a99c7e382462392a91e1a490c6be92391ab640646ea800724c62d347a08ded0e06184c3c99099166246446ac5239a7da48e47da91b51e4e46ac7478ef31c7e4aa478692431c124f8c9aa8ba1279237ac7da92a91e1a490c71f8e091b1e3f147df8b031cfe417c7444deb9bd63f146ee8bc119e63a242948b990f2216cc0d78a03221e444c74e8cb118f2353c6c487f11fbd37ae6be8fbf0bce37aa91cd3ed1f6a46d48d58e8f1de618ec7418e3f25523c346be92431c124f2491c831915ae3fcc7568d8f1f893ed69f693e326aa46ac7478ef30c763ed45d88b9ea5534fb48d592a9183a38fc6bc90fd1c7e35e49f1935512e638246238c591d9e38140058ed722b649247da81890b02412431d8bc119e640fc6108b5126222eb464550fda48a498a954ce8f1de618ec76b8fb49c7f4f8c9aa8bad26ba4fb48d58e17168a38fc9548eff21fa3c349548eff27c64d545de8c57173e3eb25decb45255218ec7db924324c63a0c5de93e326aa393c7d98cc30b4a25c480888810ea235dc86b90472232071c65b90db1b1e41948244e3f9f963ed431d8f531de643f47328e8f1e1a)))) (q (q (ReplayFast.packedGroup 6 0x1e045818fcd1a1e39f4720913b1b8e2e845d4902d212e4fb46d38ad722f140b673a902d1d4d343e3768cbe9acb40f46fe8d8ba25e2cca749cdd11f3e3a4c7705179a5aa104c4408ffa96ef2c746e38c4716ee4fb473e8c47163a371c741863b08f645e47cf8ef31d1e35e471783c51d9e362c6138e751d32049c6538cbea2f339f46238b1d1b8e3a0c31d917900163b3c9ba8d64a2f34fb48218ef31d1d2dde73e8e830c764c1460d8ecf26e942be44080731ff53cc67988bc8963b2c748578d1917523e7a857d13d163934669f68e7d1b4e3a0c31d813b207a37f489790ee9a0b2e0c5948d051a3248da89ed13d17523e7a89ece7d1d0618ec89e8ef31cc944f65c1913d215e2ddc59091791b46200c80150af970642bc5bd8d0f1dc144f6690917ca15f39f49f68189188e369c741863b22b6002c1d98ba1243a485465f8f1b21de307623d841325c6445a58ece7d27da3a0c31d8b1d27da39f4741863b183a42bc7798e8e983b3ac473e93ed1d0618ec60e8dd11f3e3bcc747913d1a75307673e8dad1d0618ec6b28c1d1cfa4aa43398d79188e11ec0c4915b00163c047db8ecf1cea3ea49ba8cbf1d3245bc3c28c7b1d4e47ac72b91ef179230cc6918d4326123bc260ed3051d9e4c549b98ef31cc92c7658e90af1de63a3a58ece7d22762c7460e8dd11f3e44f469d53b780164c14821cd79189a410a58ece7d27da3a0c31d8ef31d1d307673e86731af2311c741863b183a4c147338ecf25823ea45c38cbf1b463aa269dcb891a0a2eb472a8315086a46fc69d8d4320de2c748c9513d8da24ba432a90991d321e4c4f9920c9acb39f49f68e830c763bcc7474c1d9cfa19cc6bc8c471d0618ec0c4860722b6002c7678ef31f52399465f914918c2386466753739cfa4aa4741863b1cce4dcc8fb4fb7988e002c3c08ecf1a8139f673e92a9887a2d169f68b4525523edc31d8ef3183a3c346b2913d1d1d4aa695493b726aa35947d691dd175239aa7d6d3b71f5a4d52954d2a9276e4d5460e8f0d171245dc5a080cb247a34c40838da322cd2d069db935522ee3eb45a092a9169235945d48e6b23664b047448a7523aa4c0c411923ca5534edc9aa8d65255245dc7d68b3b16822ea473592412432349c32287891616004c8668df51d5e04ec91e8ce70452474290cd3b726aa3eb46b28ba91cd6490490c898b1d1148669db93551f5a45dc90c8e89248247549609303115248f2673d3b726aa3074786810722ee3bcc31d8e8312e64aa47448ce71c963a827d6cc1d1e1a25cc7d68bad19164c4469d8759264545de9f68c1d1e1a35948bb8e8ea76f4aa475893ed1aca4edc7478ef30c763a0c735914924c6336c68192a902ae324c60e8f0d1896494c1958605131237e48448e031d5e2d2c8da8b4918024bec9e28fd9063236bc17190311d4205bc680905316424b048d9909d1a6e3f028dad2632552494c7208d65276e39ac98292411aca4edc73591b521ba4fb46b293b71d1e3bcc31d8e832552324c0ab8d0319b6498c92986052112380c4c48eaf17fe3f641718ea1183a3c3469b82f919f6368c6eb50dda1361a3c74451b5a7da3eb46b293b71d1e39ac8da923d21ba280c74450dda7da35949db8e8f24c64aa4929832b183a39ac4c48eaf21ba3bcc31d8e8319b6340c0ab8f0d2136353c7ef8e8905c64a425a5d2632552494c4c48eaf065637e43028d65276e39ac66d8d0302ae2d2c92c8d9b23663dac5938cfd1b5e414a6cdd2591a4e0c647b592c1206236bc5908f1a9fb3366c7ec5291a5220be475053b7983a3c3418d8d3522f946d68a4902b1632307478691dd221246d47b193b699b74fb46e08d032552055c60e8f0d1aca3a24457842d25223eb466d8ea11d0618ec779913d1d1d4a465b2929122fe30747868d3f06363a547fb9311178e48548c9517fa7da2d949488c1d1e1a34fc6b28e8f1cd63bcc31d8e831d4245fc91e8b8521e23d8c5ae920b1fee2ecc83f82af174e48ac9ce517f96ca4a44454882323ee33ec8bf5291a7da4aa46498c1d25223c346b28d211a6234ac69a8d371d1e39ac84d923d1f023154879929b1c82199c4119304983b30747444d9b92e2366a60ed3ed183a359470b8e8f247a35f47049147168a3bcc31d8fb724862d340d787911d3a443c88e92a9134a39ac4118a03115240f45bb91f71a9e3f7c6d791c89c2f4d748a38c1d2552385c5a28c6f1f6e3d4c6be926317524d546498c431186467462a92b11f8d31be92191472552498c6378ba926aa324c7155147a7da4d745058529183a385c5a28fb71ea635f46b2863b1de63a3c9548c391c722ea49aa8c432537324c62a88c3253530769f68d65168a3a2460e8dc10a52451c58c8fb70c763bcc74791bb1b5234b45c292f11a8e34b45b58b851a7248246808f0523d241d45a980b1234e457c0f39170a5e34bc48ae51bba7da359496a52f18162482260ece89183a4d5462192a919264bc49318e2b9c5646ec6418e4126ed451e3d38529228d307674493ed183a2e9c9318b451aca142c7478ef30c763edc7358dc7255214a4637925718ae3eb48ee8f1906323a747ed5257a7da31bc5a28d65183a142c7478ef30c763edc2948ba7175a498c7418e6b1b8e36b492b92a9202222043a88ce90f22071c74e8b6f1f661eb47ea80a917a20c647ed4bd19a3e30f484d4fdb9fb6) (q (ReplayFast.packedGroup 6 0x2e3477991c723823c3c59d8bb721d2410c7478d651a3244f2821cc4d276e410c7678d410f012e365c68f1d171a39d46b68b1d1d322e0c6e38ba5174e142c7538c1b0c7634cc3038f45166534ce6d38c1b0c7634cc6b892d497072e3473a8e99188e2c7460d863b1ada369c5c1938122c64fb471c8b77225e35c4303875119ee002c3c08b03251e44447e68e91211e2fe465e8bf7096e169464b8ea71dea4a7c89d4bf78f02423c5fb8bf5076635c46238c5918da424c7a48d6126753d168978f4500161e047208dba971b2e3439892e916c92e366be8d6d163a2e348fc8ba5174e0aac699cc1b0c76311c9e08b771a662dac6d38c3922c2369467c8f4716f22c9c83a8cd11a1231d45df83b3225d47e658e8d6d171a47e46b68c1b0c762c746be8c472782399c9608b8d24f62e945d38b191a263cc473f4b199afa311c9e08dad22762f743818e7ea3f31bb465f4d13964a344a73fcc1b0c7630e45c68dc71cfd344e1ea8f46971b2e348b182ab16ed458e699917c971b306c31d8d7d188e4f0473392c1171a458c6898d7b964248548294e7f988e35f471c915b00161e045818e7f1af539f673e91f89d4739f47514bb79cfa2edc90251099632442298dce7d26354d769ae8e7d20cd3b8673e8ee11d0618ec7798e6518164be49028e5b2582376c6cc8e9e9fcb39f47f24f0da6ba3bc478681f91e0d4fb687793eca5ab4b549f64c759cfa31d45f64c679cfa319a599cb3326b93f0e5a28fc2a1cf39f487351e39cfa478a9f2ce7d27ca4d725eed2a917b92efe5df935c9e434aa47905231963248c25e4d2a9179144ee73e913a9c432c647104c1b9cfa3a0a747ce8f27d9471e73e91c69deb4aa477a4cbf9cfa32fa71bce3726b947fe95491fe9c7338e49ae52459cfa4fb4741863b1de63a3a6b6d3ed1cfa3a0c31d8d6d248a35b458e8c1b0e624ba45b24c1b9cfa35f46e38c471d0618ec9e08c1b1742492c6aa8c471afa31645ff8ec91f7e41348ad4d559aaa311c6be8dd50e4e445c8a987931d9e002c7df82ab18062cc484c524b9cfa2e9c6e38c471afa3754741863b2782399c960924b18fa311c6be93c11d6a47245bb4c7d997e31f473e8e830c7635f49e08e672582356c93d8c591bb24e52922cef31d1e3c7473e8d79163a3a0c31d8ef31cca39d48558dc7188e4f0474c92451bda1e4c1e28ecf1c8e37fc005832b22b636ec7538127197e406c0d79134a03739f49548da321123a0c31d8e672582406c6d68b95140644d25cace7d1d0618ec73392c1172a2ddc9429372a03744ec5fd886709d24b7c77a913515a625c480d4efba55210d43d68ddd1dea32a45b74d559cfa0aac7f28b7698fb356c6be8c47278231649068ded0f2642646c78c97199935b66b68f1d0e624ba45b24d6da7da39f46238b1d1d0618ec6b68e7d188e3a0c31d8d7d2782306c63e895713e632fc6d18d55035e479a6aace7d1d0618ec73392c11aaa39f4741863b1cce4b049ca8efb03822c9468e90529aab44ec5c38ea898fb4aa473e8ba11ab6311c6be8c591baa31f473e8c471afa375462c8d5525522e846238d7d278236b475a91171792476c7b08d7d188e381c39384e916b2454a6aaccbf1aaa2ffc7648fbf209a456a6aace7d1ab63a0c31d8d7d278249ec7338c592582376473e92a91d0618ec6be93c11cce4b046ad8dad18b23d846aa90f5179131f689d91db1792355488b8fe516ed35b68558e751ea23bcc7328e8f1af24f047338d6d22de3a9c5d68e99034231f463d8cbf233242ac7808f8b25522eb47a890ab172a0df49348bd31bba44d42b6905113021eb477a4f8ba58206bc89a5199a49237748cc81af22693c768558f1d226a2f04236928e96cb2d9489a4d6d9cfa2c746238d7927823a0c31d8ef31cca3d4473a90ab1d3237b49228ddd0f26391c1958dbb1d4e2eb48cc81af2269466673e8e830c76399c6d692c1172a2f4c0c791352276280c9b953959b5a3d8450191e6a22f364c3098cc10f223b3c9069116a49739f46238d7d1baa44ec6ad8e830c764f0493d8e6718b24b049258c471afa37546ad93c118b2406400393951ab6002c3c08ecf241a3b9c88b8d7b1b22184c6019198a72b3efc8ad83ed1f523b3c08c93951ada330438185291f15492e6ec8cbea137445c0054b779cfa3a0c31d8b77213541366ad83ed0b0241349254ec980163b24767920d222d376695490f518c2430c5e48d55199d41363c98e052126325c8264ec9992a3b226aacd931aaa37648cc85b29d6b255c6ad8d7d18b23b9c3818aab0f263b3c7598eb511ca3d9c5018bd7207a325c64a8aab03c6384460784ff212e42640d08c85191a3b9c1e28e63197a15b47a5503d8f263b9c0d091e69ec339f4741863b26e62dde7798e64963b2c746b28b769e634aa46e087030c263cc466753058bce42626b2cd65260a04ec6b253059cfa0aac9828f61188e3a0c31d921d242a32fc882913b16523d1c7798e6523ed35966b2903d1bfa39f49ae8e830c763a4c6c54bb59b2637626b2ce7d1aca2ca46d38e830c763a4c7798e651742487490a8bb5197e3c6c97593ed1b4e002c1d98c1d25a94bae897860725d535ee6608b691b1e364484c85e7222d343e954861323fd359673e935d1d0618ec7498d651cfa369c741863b1a1e35c46bd8ba325d5343e73e8189188e3a0c31d915b0016) (ReplayFast.packedGroup 6 0x3bcc7328e751ebe2ddc3478b649ebf2e4c6978e431ebe31fc8b34e43928e390a968cbe325a14af60fc8b2ca11b42344f98e98a11b42347328c1b0c763bca846cd9d18362e347b98f531f4242345f18b770d1e2d92846d08d183618ec7078e3724ba3b3c3c892bd170a3f249729007023e2cac9dc52bd96ee2ed45e492bd200e4aac3478c57226942367538f8d983618ec5c68f731ea6383c71b8eb11f1a49747678791078a3ca43c98ba11a3e2ed484b908d20ca42627c6cb7725a347745c28d2f1f924a847af900725a23e34859865aa4173c9c5c28c1b0c76383c7128e371bba0a349058f5d03f24a845bb4d1597c62ddc3479134975f2e1471291bf03f22ebc8b392ab1a2a401c5ab907e97c73f2472153db98362e346a18f731ea6491431d8e6727b639d47798e6517c645bc7538e8b17812f8e60d863b27b63bcc73a8b8d1a86491496f8be3183618ec7798e651ea239d45c68f731ea6399c5c8913b188a4d7492e87931c8e4964195937d17823a9c649901f26d60af49768dca97832e4471291bf178207e477892ab1646401a778cef11e1a2ebc8b39165023e4a72712c11111e645929edcd4327b649125adcb9105162d6c1458b911c492d6e5ad90069ccf2f8c60d863b2582399c74693689c4b118471253db97c6306c5c68f731ea618ec9ed910912ae32fc6208ef31cc944265f18c1b1ee63d4c31d8ef31cca44249ae8c4125a632fc6dc818f022a3bd496d913727e215ec44091350a5233a45b781c6a7b72f8c60d8b8d0c764f6c4ab89f303fa3bcc89b8e65197e44245908e2d2636401a9edcbe3183618ec7798c951cca4d7296fcbe318363dcc7a98e6522124d746208cbf24ba1e4c723925906564df496f8ef527b62c945d8818f20d14f6e75386a100de4082969cb2525a64f6c8034c41a2120a2c59292d327b6401a906d13b1d3248345b287931d9e310467a9304992b311489d8d811ab649743c983c51d9e3ca43c88c95212e22048328ed2992b49646c88c951e9a33346c39098a6bb306c7b98f530c76442471b935d2682401a6a1cbdb17b2306c31d8d431b8e2db46a18bdb17b22e3487a8fe723ea1e4c8488e1923ea3b3c3c883c50f2609a43398d8110f62e846e38c151d7e32fc6138c2b024e434c75391371bc232246428f27177230b46ee4e199c322f645ed91f50f264244291933c9c3332fc7f282291cfa44ec70c8cce9fcf306c31d8ef31d1d2db673a8ef31d1e2db47f387932122148c5b24b6d8ce631145c693e51cea3a647a88bdb17b2306c7d08b6d1cea3a645e18673188a371c5ed8bd9262a1e4c1e28e471d664244195847b0aa240e46538c85197e049c9794b6da2762e1459490c327724c545b6831511161e4c1e28eb32122398c23d85512072329c24680b3190a32fc7e18ef50ca6081c838806723e541c683893ca97872e349f28c1b0c763bcc7328bc322924b0287ad0f51b8e2e9c9718bd917b647f43c990911d9e1e448a28bb5179234047708b2720a5451660d863b1de6399473e93e523824b048a292e724093b4e7699098a5c715645ec8bdb23fa1e4c848847b078a2e8484b8c2725c543d660d863b1de63a3a635cc6b1cb14d7e8fa8e0500262f645ed879321220f14134867326bd430e73e8b8d27ca2f0c78792c09a87350c60d863b21862f6c5ec8c1b171a18ec87a8d27262a1e4c97090909a4f306c31d8ef31d1d430e77990c31d1d31fe0fc91be9a87306c5c68fa10c76350c5ed8bd918362e347d08c7f23ea1e4c76790910f22349c8fa8bd917b61e4c11490909a4f349c89d8b2923b648dc5e48d151a4637cc7f28cf11ea62e149dc811f1b4645726a1cef31d1e4f945c28d431cea3a6460a8def197e3a9c5d68d5d23dd350e89d8b29246e4ee468a811f1b4645726aecd5d1a8646fa6f9cd8112ae37ca693cba123ea38140098ecf0f220f143c982690ce6312443d8d2717fe32fc6f18c270f0a36e48698db127d6425c66c8c891b822da29afcc4910f6306c31d8d2717fe378c6d18c2718561d2c9af93e51c1e38da63fcc1b0c763bcc74750c38ce62f645ed90c3262a1e4c8488eb308f640e42a88e4706560f1473189c3171a4f946228e75170a3a6418c8c7f0166321465f8ef51ca639347534e53975a21fc3d68e52a1872e349f28c1b0c763bcc7328e7517864b048a48e9898c331848618ccea2934f943398c452292306c31d930323822c5466791f71f524d7423d83c50826329a5e1cb85183618ec7798e652292451484e920517862c9c73091bea5c3270c98a8ecf11ca15443c892e1197e1e1433983c508f6434c723832b0f2643249f5913b0f2231146c18ba1176a2f24996914d176637847538f691d3137866f090971b1e322465b50f5a1ea306c7d093e51cfa2e147888e7d27ca2edc3398d81188a2e842ac89571f521e4c72384b5065649e46f29097063240c42949134976f32fc8e0878525822edc8a292e69e2344ec59492371e1e4ee468a92c1023e45745db8a372139393680f8c331e223932973cb2720a537969f88c57175a379287acc1b0c763bcc74750c98aa2360c7798e8f13864c5476788e50f224b848648ee11b464af2864cbc9028a4322970cd830e06255c9704da1997e360c6d08b2121ea4c6c5e492e7028a3faa787cb2927b6333c697864923c147069818b212636333a5c6cc1b0c76))) (q (q (ReplayFast.packedGroup 6 0x2f5c6198ca3167232ac6548caf16de456277ed1cf226a2d9477e93f09e4f479c5b289e303423d047938efb078942465c68d3f212232fc4488cc70f0a464c5bd8e7d262a181c8634e7d9cfa2eac6674cfd99fa2e345d093c105562ddc69b8e05197e11ac64581af24d54f066bc8c4d19fa4f048e3913b1ec237746f68a0323cd37766ee8cbf1e5e4fc45019134965b2cb4793526ba3ce44d46f693f0991725cc5d68c8b24d64c440d791349c0b44ec6bc8c4d1ab61c9c29d8e051e824cfc84d8cb49e5f3cbc5c64ddd989a2e349248ddd2276391c195927914064fc489a4ddd9e82403c89b5249974225cc5d68c8b2492002c7678f41213549266bc9249140637747938b6499fb31345c68d3f276e3b3c9ba92bb262a371c65f8785198e464c5bd905319fa39f46674e0597fe316462387931d9e391c702800b0026456c9248de3209627a4771508f91ca2f5a666d09716152d8e5c68da316c52f5e5eb8ccd211e32846028993230d38c67188b8c9bdb35e462682991bda33fc79c931899ff278c67f4dd799f2375a98ccd79189a1e4c3c093189c63298c7184dd79a6e375a848cbdb17b24aec3c983c5212211ec6138ca717423d226ebc46b1bad2e365c690c31ba2350c6968b8b22be02c49044b8d971a4f92861cc1b1a862e348618f731ea63e8460d863b1de639946c690071b462c9c5b550c39a86430c5c58c1b171a3e846858b291a5a4ee408f8da322b9342e6a190c31a5a342c6648d0b1a8647dc882921d197d47de6858c1b0c763bcc7328e7d1a86430c5c68fa123ee342c60d863b1de639946a190c3171634b49ea8fc922c602c48ae8a3719a23a948ea8dc71b66439c2918fd0a3ab1bb465f51f7a3ee333c8ea8c7f1e7a3db483d4f3d9e7a48149f8852322693cf690e8cbe98ff2e2c696915f01624822664ce75199231fc7538f3d243a32fa664cb8b1a5a457c05892089e7b36cc79e90e698ff332463f5105989244ec5ed8bd9220a1e2411490d4a40b36cc1fc90e69a17350c8618c1b0c763bcc7328b8d1f42342c9028b271b462dae5c58d2d16d64574058811f1f1e2e8c837507b99fa2c9c5c58d2d199207e483d4d0b9a5a4b045908d0b17464b2a861cb8d27c9350e5c68d43218648fc6888c1b1ee63d4c6e88c3c9a2348fc60d8b8d21863dcc7a98d431ba23e847338b29183618ec7798e6517223a2c8b38d1122ca4aac9699007256e006c6b94c3d983618ec7798e65187a2ddc5c28da30d1e459c8b292ab0222401c8f693629ae7047c837523f98362e348618f731ea649146a18dd10c762e1491f8d7318363dcc7a98d811eba37445c28c1b0c763bcc7328e8b2556459480389ed1646400a7aecf5d1ccd35ce7798e651c6e35cc7ae8e671d164aac8b39165200e047c0888b23256e46fc5e7929c9ebb44ec5ff8dd1247e2e146228d5b183618ec7798e371cca0a3461e8b771eba1e4c1e28f291cc6368c8b28dab1d22423c65e8cab2132361c6518faaa187350c86191c11f5221ec3398269171a4f945ed8bd91ba2306c31d923f1c6e35cc7378793078a4244794837508263fec8698c891742425a861cbdb17b2350c6e88b8d183618ec89d90c323f609a443d935f27ca48fc71b8e6f0f263b3c70290910666004c2918e68a3f737448fd8e751ea2371c8b78d3b1d4d3d468fd8c1b0c7637445c693e5247e38dc6b98b851ea219cc6228bdb17b238bc3c983c521223ca41ba84131ff632a46ee81111b464592861cc1b0c763bcc7474fa98ce62e347d493e517b62f646e88c1b0c7648fc8618e371afe270c98a87230f260f1476790911e524344472847b06ea488c6768ffb195232249144fa9a7ca3ea41348bdb17b219cc8fa8793078a424460d863b1ba248fc71b84131c9e318475393f11ef644d27d4cfa927c9393e7278ef517622e143f990d3024a32fc3fc81271f053ea65ec8bdb1b0239f47d4879321223b3c47283c51e5219cc6e88c1b0c763ef44e185511e1e48fc71b4fbd9ba23ef2787c3751ff6269c6764fbd983618ec7798e651cfa3c3c7de4c618fc621ac84c4fa98ce6311498a8fa918c232fa8e0cc1b0c763bcc7474e699c1639a28fdcdd118362e3431d93e523f6255c7798e7d27d639943c99315238147ee6e88b8d18364f9491f8c4517b62f6431d91fb0f26424462291fb078a3ca43c98d811c6e0dd420990af1742425a8e0d1c11f7b3ef49604d43971a306c6a18f73248a3d4c9ed8d151ebe306c5c68f731ea642349688dc712ae27cc0fe8cbf226e3c9c5c98bb10ff23e0c5e992bca5a3306c31d908d1de639946ce8b8d1ee63d4c9688c1b0c763c9c6c092bf0f260f147678f290f22482c7678791183618ec7798e651b2233047128be316ee0cdc63591349c4b2e147078e251c6e3d346ee520ba12e368c5c28e0f1c4a38dc8328ddca57f306c31d8ef31cca4afc9058be316ed4b469688b770d1e368c60d863b1de639947c693f122693d7e60d863b1de6399473a8d9d1ebe4b445bb8d1f16c934569ed8c1b171a350c7b98f53248a345473a8c9513e607f49f587931b46482c89b4c95983618ec64a8e371b46383a68ad3db18362e346a18f731ea6491431d8d15248a3e4c9064d159de6399468a916f1d4e368c5d74d15983618ec7798e65215644ec6278b8d1ee63d4c68a8e0f175e38dc753925d1c2649ba7afcc1b0c76) (ReplayFast.packedGroup 6 0x4f9460d863b1fd638dc6d18e0e9aff4b048d98a7527ca2e146bf895d16ca2e349f2816f1aa6306c31d909c965b2cb473a4feb971a4c5476788e51afe05bc6a987231fd64aa49124b21969244ec9818c1b0c763bcc7328e8f164236145c693e5262a391c1958d5b188a1e4c53a8b651a62324c9ee875520064f946e88b2d203e4fac73a50039b464aaa590d1b325822e349f293151d9e23943c98e4714ea270c5c28c1b0c7649ec590900327ca2d245908c1b0c763bcc73293a1236612d489d8f2126da264c5e48d0103be414a801cda31c1e400c71b89ed0e4636846e54f239e464f92698d3e51b463c8c955509da13a34c46928e7518e638da84ed3e51b464572981cc1b0c764c0c7798e64a6072d249f28c1b0c7649ec981909d23a24e849605303a7ca2d249818e86a7cb2e349f291e30dfe2e349f291e30196303c5a48c0d183618ec93d93e519c233e460f902b167e35ec94353e5a7ca307c6bc8b29243a32fa594cb291f3e311c5948c1b0c76369c96a912f00161e041d98e4124220e0473a8e991d4e0c6425b880b2026435a7cfd2111f3d311e5948c471b9e3e7c6be4b2996522ec45c74d7d9afa371c6824d7d9afa306c31d8da71a1e47fc96a8d93225a44ba623cc47242a47a490a8dcf1f3e355a8f4d21123d22f2417190ab1cea3a9c929880b13124ccc89a521596522ec45c7cb8f242a4f5a6abcb8d188e19fc6be91e9179228d46ab82e30c26364c7f74c47988e3dc489b8bdd02ae324c76f8d7d06d60fe43098fe89dbf484474c4bdda3d22f227b8cb29171e2ec490a850b1ee135e65c68c1f242a35e437f8c0b2276306c31d8c1f17ba2f2c76f4d7981962e3260fcc1f248a478c5c68d7925f61e4c62291071e8235346405107981a303c5c68c451af24bec3c991071f2e491c8dc9185267e455c6a6cb8d25f629b406586ff1a99478e5c691e32661307e9f28b49183e425c7589231183618ec77952319cca48c45c68eb125761e4c8448bfb078a156433991a51cb206849d490cf1dea334c77e926a9cb34aec7678e59181e303483c9134a46332fc7f29231170e4e0c8e88bdb262948c65c680cb1af2311c60d863b24f64b04918909d17b649ca84bcb8d183e032c8d28c1b0c761bfc84b8cbf17b237b45c68c1f234a2dfc8558823226937b66f68cc7183618ec93d8cd5213a4b045908da324cd331e6638ef31cc92f665c68c1f212e32fc37f80cb234a306c31d8e9917b2306c31d927b19aa42749608b211b46499a5ecccc71de639925edcecf17b62f6430386ff2075433e60590cf1bfe0a142d2930f16de38a43ab92fc9bdb39d47cf8dec998f2d2466391d096ff2e3460f9097197e1bfc0658c1b0c7649ec7798b7f17122c841be8f350b0e49a25bfd2c116fe335484e4e999cea3a6284bcb8d2276469460d863b212e36bc73a8ef3171a399495d81a11b46156418c8e47096a40c46e086ff0196306c31d927b1eb62d248e491cb23a13d6e9608b7f213a33e469b8f5a9b5f4ea45b251c9964247247908daf18b5307e60d863b1de63a3a8c2cc0d171a36146bc8d5b051a461460f8c21208240fc63b9044a3732e3497d879314da19dc99f91b901961bfc6a64b7f96922e3473291b301964b0284bcb8d25761e4c89d90970d6e308c5bf4c0b98162e325a4cb49171930366068b8c9b0b36145c64c0f981e2e365c693b71a6a0c6c8be53b7971a4edc7458b2d1d32041c753924522de375c5b288411ba233f462789e3096e40841958e471c7a1c9c6ce8cbe9d173a2c9db4cfda48a2e349db8d3119fa37440838b2d16ca3a9c74c916f25b933f667e93b69baf49145c693b71a62375c8488dd1165a2d9474c916f25ba399c6d68c51212a3ee49818b769b5b4edc5c68d31248a375c8488dd1165a2d9474c916f25ba36b460d863b22763bcc96f52dd98a212dc96e84b711da2f646288d3f17424dac84a92c50c0a089c67f8e3d244232fc6b58beb11221e149a791eb21ae42645e48dcd0dc23dbc6e08b36a5bb44ec96e8cbf15264ab470990209baf4edc5c69091020e2cb47535091a1224eda6cecc1b0c763bcc7328d9d171a390c6eb4b2d804e06745964def84d237bc70a8ccd1c1536765bb8d9d1a3d3a2e5c28b8d1a62368c8b3539fa73e401c7458b2323c142564618c930f26391c195909526d6409463d9096a1232e145c68d311b46459a67ecb85171a34c46d19166a76f49149f293b7227633f48488e311ba23bf45c68ba112e62eb45c48e550f5a3bd45ff8cbf16c60aac5bb4e3199fa42447338dd11c62306c31d8ef31cca33f4848913b1af2313462c8d5b17422e346e791cf19fa42447338b871ba22e344b98bad1caa100c79351cfa39e47743038aab218a324c80787931d9e391c84751dda3ba44ec7b092590f263d048f34e31997e38c477e53b7a76e3bf45c68d3f12e648da9dbd3b7171a3b9496e8cbf189a406425a872712e64c7c5c4929f1b5e3bd42239285034225c471a5285835e479a772c1af24d537b66f68ea6a76f4edc7338ee5183618ec9db8e67170e3bcc7328b8d25ba32fc942924916ed3b9677283d523913b965bb8a0324d54ede6268b8d276e3b947678dc726e92ffe0538bff1af231343938c5f1f12278c63881e2a18b2aac30391cf1af2313462c8d5b174244dc4f181a11e821e4c1e28ecf1c8e431473188e50666)) (q (ReplayFast.packedGroup 4 0x3a9405893d526692e2e5908b8b27c934b65908d2d27c92c865908b651642306c31d8e8f171a0cb45904e8f9d1e2e349f28b49183618ec43d8ef31cca3ac489d84a71bde3c8c6d192a125564742747cef31d1d2d969f28b6516ee3f245a48c8696cb0cb45c64eb19d622e345a493e516ca306c31d8ef31cca09a4339887b18922ff45c28d2f171a4f945c28c1b0c7625746908e0d0f26368c61184a71b96383c8b293eb1c6e374479191cd1d9e323a697d1d11a5e3f949d98de31b4648ac2608f2322cd34869f28d211b022cb45ae4b6596ca129c5c64ecf9d9e1e441e28f2903fa346c83290d896432c849228c0f16924f9460d863b181a2cfc7518c671de633847328d2f273d30366068c0f171a2d2462292fb0c0a1e4c81a8b3f18ce32fc77381a1005631c265fccbf1afe303c9f28b3f18ce2c947108b5a9aff44ec6bf8c8727ca2e4462284e112ba4aac6e58dd11e4607f46498ff8990f306c64390069c43306c6434c67981a319c710863b24f640aa6bfca7517192c865a48b8d27ca2c846bf8cbf170a3ac49818c1b0c763bcc7328e8f262a3aa496091b314ea4f944ae8b851a622d9489a8e7516ca3b3c3c8879327d64a345da91fe9ceb39d47f0909e9d53368c7544d7f96922e349818b21183618ec7798e651d1e4c5476788e51afe) (ReplayFast.packedGroup 0 0xb8b1a5a302c5c693e51642306c31d8ef31cca368c98393e922ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000000000040080060000000000040461000000040400800400000120 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000000000040080060000000000040461000000040400800400000120 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b48 : plus l z d 48 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ _s 47 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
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
  exact peel_all [5,8,34,47,58,66,96,101,102,106,114,161,162,175,186,234,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b23,b29,b33,b48,b50,b51,b53,b57,b80,b81,b87,b93,b117,b121]) rfl
