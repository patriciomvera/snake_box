import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4522453)) (leaf 70926889607285)) (.fork (leaf 51407077454) (leaf 4522461))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 633)) (leaf 67626341195803)) (.fork (leaf 100617059360903) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 1109271653573455062323789299776)) (leaf 4342043)) (.fork (leaf 911196409186092210184164016208) (leaf 4456929))) (.fork (.fork (leaf 139104664330421) (leaf 1247920940039705221737177612408)) (.fork (leaf 4243763) (leaf 136904298930391))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 1178586625400023222798062420060)) (leaf 4530727)) (.fork (leaf 53795217) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 473711993635)) (leaf 35737416605713)) (.fork (leaf 593) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4555261)) (leaf 4555235)) (.fork (leaf 464449839883) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 44535523156041) (leaf 57731139051561)) (.fork (leaf 58186665) (leaf 1148880900271092483464258715728))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 107212249784323)) (leaf 53331750412361)) (.fork (leaf 4473321) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 54499815)) (leaf 4309293)) (.fork (leaf 4424129) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4260209)) (leaf 926053502972486242928262037558)) (.fork (leaf 96214716899371) (leaf 53328528777233))) (.fork (.fork (leaf 4571585) (leaf 66526963769417)) (.fork (leaf 35736342732817) (leaf 55974555))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 140204578889967)) (leaf 58384685)) (.fork (leaf 127008828317795) (leaf 4522489))) (.fork (.fork (leaf 56367819) (leaf 85221614641283)) (.fork (leaf 473846227747) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4309347)) (leaf 4391287)) (.fork (leaf 68727597867061) (leaf 51132995575837))) (.fork (.fork (leaf 4325683) (leaf 4588013)) (.fork (leaf 99509627953173) (leaf 911196409186092210183895384112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 140202833862863)) (leaf 105015105675311)) (.fork (leaf 4358513) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4276597) (leaf 141303419248833)) (leaf 125909315919971)) (.fork (leaf 458543538941) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 72018481422339)) (leaf 58383297)) (.fork (leaf 68727060930605) (leaf 4440549))) (.fork (.fork (leaf 4424185) (leaf 69825498701855)) (.fork (leaf 4424161) (leaf 4456951))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 53332287299657)) (leaf 4292939)) (.fork (leaf 1168683104938148213610415063128) (leaf 466194883345))) (.fork (.fork (.fork (leaf 57285435) (leaf 4456849)) (leaf 62128917192781)) (.fork (leaf 70926889525345) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 57629541)) (leaf 70926889394241)) (.fork (leaf 1158785629363652716749034520660) (leaf 43354087511))) (.fork (.fork (leaf 31339772813353) (leaf 138005152948451)) (.fork (leaf 645) (leaf 50064736314))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4440571)) (leaf 4407783)) (.fork (leaf 4489679) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 58384681) (leaf 85218258296859)) (leaf 110510650499207)) (.fork (leaf 841863304062539150880236142612) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 106115557138605)) (leaf 990414901474535384244131266576)) (.fork (leaf 4588017) (leaf 119311039013061))) (.fork (.fork (leaf 4325685) (leaf 4342113)) (.fork (leaf 68726792233005) (leaf 140203773255855))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 131405666967751)) (leaf 629)) (.fork (leaf 140204578660475) (leaf 4276531))) (.fork (.fork (leaf 96214717030447) (leaf 99513654550581)) (.fork (leaf 35737953558581) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 58384705)) (leaf 1084509830362490931463398277174)) (.fork (leaf 76425118900227) (leaf 132506252353681))) (.fork (.fork (leaf 54663675) (leaf 141303956185305)) (.fork (leaf 132505178546321) (leaf 35738356146207))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 55630449)) (leaf 965653078595662189055595044870)) (.fork (leaf 623) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4292941)) (leaf 1129071441495734758279361364040)) (.fork (leaf 140204578824383) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 55040553)) (leaf 1188499817268446144018875940960)) (.fork (leaf 141304358969569) (leaf 95119232573485))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 68727732084845)) (.fork (leaf 1129071441495703231432567619656) (leaf 140200686117023))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 469148033815)) (leaf 136904298930377)) (.fork (leaf 57662313) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4489665)) (leaf 106115691372703)) (.fork (leaf 51132727140365) (leaf 13745036271621)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 140202699514015)) (leaf 91819355463811)) (.fork (leaf 137997098901619) (leaf 54628696190))) (.fork (.fork (leaf 53017886822) (leaf 66524279119913)) (.fork (leaf 54494462076) (leaf 841863304062557166928214507588))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 87421577420827)) (leaf 4587989)) (.fork (leaf 124802288099427) (leaf 4522487))) (.fork (.fork (.fork (leaf 54696447) (leaf 7129)) (leaf 4506085)) (.fork (leaf 935920755438411884356153589818) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 62125695688749)) (leaf 131407143362735)) (.fork (leaf 53823291506) (leaf 57252663))) (.fork (.fork (leaf 4506083) (leaf 698225385127853240133640929290)) (.fork (leaf 122606352326811) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 4571575)) (leaf 4358525)) (.fork (leaf 1247920940039705221736103870584) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 62127843418129) (leaf 123705863905425)) (.fork (leaf 52883652708) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 54843921)) (leaf 74225826193411)) (.fork (leaf 4506031) (leaf 59930430972003))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 47245819920)) (.fork (leaf 464718308107) (leaf 1163730740281207899548793618518))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 67626072694811)) (leaf 45501833335)) (.fork (leaf 62125695672361) (leaf 56498907))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 1129071441495734758279226654792)) (leaf 132505178595473)) (.fork (leaf 99517816021045) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4440501)) (leaf 55958169)) (.fork (leaf 1143928535577249675705230868558) (leaf 41743278143))) (.fork (.fork (leaf 139105067229307) (leaf 18143888220177)) (.fork (leaf 940910596906454227163330347068) (leaf 70927023743041))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4538831)) (leaf 46843117578)) (.fork (leaf 464852542219) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 4555257)) (leaf 136904835915977)) (.fork (leaf 665) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4506057)) (leaf 871577492225609516479488393296)) (.fork (leaf 118208171548823) (leaf 139104933028021))) (.fork (.fork (leaf 4424177) (leaf 136903761928345)) (.fork (leaf 57645927) (leaf 4374837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4555237)) (leaf 140202833862815)) (.fork (leaf 141304358985951) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 657)) (leaf 122606218076311)) (.fork (leaf 55530505150469) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 443777786579)) (leaf 841863303177095435342177665044)) (.fork (leaf 136904298930329) (leaf 5014111))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 475322802985)) (.fork (leaf 96217938911367) (leaf 55531042054213))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 99509359386645)) (leaf 122608365592731)) (.fork (leaf 50601672770) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 43756789853) (leaf 57731139264581)) (.fork (leaf 4342093) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 1158785629363652716749034913876)) (leaf 4260129)) (.fork (leaf 105015642808479) (leaf 226))) (.fork (.fork (leaf 130303739125805) (leaf 4440517)) (.fork (leaf 58384717) (leaf 140204444672215))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 66528037642341)) (leaf 98416693764227)) (.fork (leaf 453979579121) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 437468783299)) (leaf 136903762026697)) (.fork (leaf 11545476112387) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 46734412161093)) (leaf 461765157637)) (.fork (leaf 131403384741935) (leaf 4260217))) (.fork (.fork (leaf 4571523) (leaf 4325717)) (.fork (leaf 80823433846787) (leaf 128107668971721))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 67627817787491)) (leaf 106114751766673)) (.fork (leaf 136905641205941) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 138003542139035)) (leaf 4243739)) (.fork (leaf 138003407855771) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 643)) (leaf 452368769771)) (.fork (leaf 4325697) (leaf 476665144109))) (.fork (.fork (leaf 4440533) (leaf 55777923)) (.fork (leaf 141304358985975) (leaf 58384753))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4211019)) (leaf 58006419)) (.fork (leaf 461496689413) (leaf 57728185999369))) (.fork (.fork (.fork (leaf 4227393) (leaf 931005867666333557036501762104)) (leaf 4268551)) (.fork (leaf 46734143692805) (leaf 1208304440340565946931072008296)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 53332287234073)) (leaf 99513654485013)) (.fork (leaf 127007083520135) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 49796268086) (leaf 26941189365777)) (.fork (leaf 822053845287203943693542785036) (leaf 43891023967))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 70927023808609)) (leaf 4522491)) (.fork (leaf 137997233119323) (leaf 70925010083873))) (.fork (.fork (leaf 54352341) (leaf 122609573945543)) (.fork (leaf 4424149) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 4374849)) (leaf 140204444672231)) (.fork (leaf 1228113899115946189564484649072) (leaf 99513654517813))) (.fork (.fork (leaf 107211712913411) (leaf 46732801155093)) (.fork (leaf 4587977) (leaf 131403384938543))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4489713)) (leaf 70926620958785)) (.fork (leaf 851768033450251791294590943256) (leaf 128107668906121))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 119311441666201)) (leaf 4522465)) (.fork (leaf 655) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 125908377215173)) (leaf 70927023743073)) (.fork (leaf 45636067449) (leaf 24740957921293))) (.fork (.fork (leaf 122) (leaf 4473223)) (.fork (leaf 114912858284177) (leaf 7147429601283))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 461630923525)) (leaf 45631544647683)) (.fork (leaf 1134023806189555049689116655690) (leaf 4243813))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 140204577906811)) (leaf 96218744414255)) (.fork (leaf 458812007165) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 53332555702301)) (leaf 56138415)) (.fork (leaf 52212482138) (leaf 29140078338053))) (.fork (.fork (leaf 4227361) (leaf 68725987057741)) (.fork (leaf 29140078370853) (leaf 85222151577731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 121510330671253)) (leaf 639)) (.fork (leaf 1242966761957119472988094644342) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 4489723) (leaf 106115288703129)) (leaf 35736342700049)) (.fork (leaf 4243835) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 46173003905)) (leaf 4456953)) (.fork (leaf 132503030833297) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 4407791) (leaf 96217938927759)) (.fork (leaf 139100905971885) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 123708011454617)) (leaf 67627683438675)) (.fork (leaf 4522451) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 106115288719541) (leaf 132507191861423)) (.fork (leaf 713101822022495500225963294736) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 141304224768237)) (leaf 123710025162911)) (.fork (leaf 128107132035209) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 123709085573265) (leaf 1158778375661147563935220793428)) (.fork (leaf 48934106603603) (leaf 443375084243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 5218508)) (leaf 911196408632676376074215096368)) (.fork (leaf 53205321) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4489631)) (leaf 87421577486363)) (.fork (leaf 85214097530891) (leaf 4972590)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 1247920940039705221737177874552)) (leaf 62128917192777)) (.fork (leaf 4407767) (leaf 4227453))) (.fork (.fork (leaf 55530505183301) (leaf 117110136316053)) (.fork (leaf 56531679) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 62126769446957)) (leaf 4325661)) (.fork (leaf 68725718556701) (leaf 4587979))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 55531042086981)) (leaf 54335955)) (.fork (leaf 48934106505241) (leaf 68725987057749)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 69827109511223)) (leaf 53332287332425)) (.fork (leaf 130303739076653) (leaf 55810695))) (.fork (.fork (leaf 55614063) (leaf 53746059)) (.fork (leaf 457066963705) (leaf 4358523))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(monoC true 6 2 (by decide))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4538849)) (leaf 127008023060679)) (.fork (leaf 70927023349823) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4227409) (leaf 1262776220732490710621275799678)) (leaf 24740957888517)) (.fork (leaf 58384761) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 68726792429613)) (leaf 1109271653573455062324326301760)) (.fork (leaf 31339638497305) (leaf 4587991))) (.fork (.fork (leaf 134702591025205) (leaf 1208304440598833875863278518376)) (.fork (leaf 35737416605737) (leaf 4506059))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 85221748859011)) (leaf 87421443301511)) (.fork (leaf 44) (leaf 470624609051))) (.fork (.fork (leaf 476933612333) (leaf 68725718491165)) (.fork (leaf 455456154355) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 137997098901595)) (leaf 4473301)) (.fork (leaf 141303956250817) (leaf 133606166782051))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 133606032564323)) (.fork (leaf 4391267) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4374835)) (leaf 443509318355)) (.fork (leaf 4210971) (leaf 133))) (.fork (.fork (.fork (leaf 4292893) (leaf 56515293)) (leaf 58384669)) (.fork (leaf 83022322917507) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4505991)) (leaf 111610833232003)) (.fork (leaf 4235779) (leaf 84122371432583))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 88521357615255)) (.fork (leaf 55401045) (leaf 891386950410734484999266664520))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 58219437)) (leaf 4588001)) (.fork (leaf 64328477483107) (leaf 451160662759))) (.fork (.fork (leaf 4588009) (leaf 43488321625)) (.fork (leaf 123710025212113) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 464584073995)) (leaf 4505997)) (.fork (leaf 110511187435657) (leaf 22541666230281))) (.fork (.fork (leaf 132503030849709) (leaf 4473289)) (.fork (leaf 68725718556749) (leaf 109411541508227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 42334217674757)) (leaf 439079592649)) (.fork (leaf 457201197817) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 4588005) (leaf 980510172086854270676569718796)) (leaf 1064700371882249584611865968782)) (.fork (leaf 57729259741193) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 58039191)) (leaf 4325755)) (.fork (leaf 4374813) (leaf 4456911))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4522493)) (.fork (leaf 4407759) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4407755)) (leaf 141304224555201)) (.fork (leaf 53008689) (leaf 463107498759))) (.fork (.fork (leaf 94018647187587) (leaf 55024167)) (.fork (leaf 4538783) (leaf 4489647)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 135805726941411)) (leaf 106113677910169)) (.fork (leaf 931005867408065628105368862776) (leaf 95115071168557))) (.fork (.fork (leaf 4243837) (leaf 100615582834823)) (.fork (leaf 140204578857083) (leaf 1257824460501553204927940493436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 127007486189767)) (leaf 124808194449539)) (.fork (leaf 4473317) (leaf 53401953))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 4538845)) (leaf 4358451)) (.fork (leaf 58399683) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 64328745918563)) (leaf 4473241)) (.fork (leaf 57105189) (leaf 132506252353743))) (.fork (.fork (leaf 123708011454609) (leaf 172)) (.fork (leaf 123709622493385) (leaf 4374811))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 53328528744465)) (leaf 123705863954577)) (.fork (leaf 55528894341157) (leaf 57826173))) (.fork (.fork (.fork (leaf 42145980485) (leaf 585)) (leaf 4260225)) (.fork (leaf 4276533) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 61027123585063)) (leaf 4571537)) (.fork (leaf 29138736029701) (leaf 125906229502117))) (.fork (.fork (leaf 96210421899303) (leaf 4506087)) (.fork (leaf 4301323) (leaf 4473337))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4243741)) (leaf 136905775440087)) (.fork (leaf 1010214688548219814063071363096) (leaf 54483429))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 123709085573321)) (leaf 119311307415701)) (.fork (leaf 4227429) (leaf 48933703852041)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 88521357615247)) (leaf 53332689952847)) (.fork (leaf 135804653084887) (leaf 4334095))) (.fork (.fork (leaf 4391269) (leaf 141304358969537)) (.fork (leaf 4309361) (leaf 101717107974297))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 96211495673871)) (leaf 130304007577645)) (.fork (leaf 990414902064898750246514917392) (leaf 58384765))) (.fork (.fork (leaf 106115691307167) (leaf 440690401997)) (.fork (leaf 1059748007188411278803332268172) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 47380054034)) (leaf 53331750412365)) (.fork (leaf 4227405) (leaf 38521659407))) (.fork (.fork (leaf 123709622493337) (leaf 56711925)) (.fork (leaf 4497955) (leaf 57072417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 123] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 438945358537)) (leaf 4588031)) (.fork (leaf 469013799703) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 4506097) (leaf 99517815234611)) (leaf 792339655980340863884071403552)) (.fork (leaf 136901614297269) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 138005018534011)) (leaf 96214716899343)) (.fork (leaf 56187573) (leaf 55417431))) (.fork (.fork (leaf 58384741) (leaf 5021748)) (.fork (leaf 54532587) (leaf 478275953455))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4424089)) (leaf 120407194820635)) (.fork (leaf 4530727) (leaf 4456897))) (.fork (.fork (.fork (leaf 4407727) (leaf 4506065)) (leaf 476799378221)) (.fork (leaf 136905372803273) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 22541666164741)) (leaf 85218258313243)) (.fork (leaf 70927023825015) (leaf 440556167885))) (.fork (.fork (leaf 53565813) (leaf 40133315338245)) (.fork (leaf 53778831) (leaf 4588003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4358445)) (leaf 1084509830362490931464203714614)) (.fork (leaf 44535388905489) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 458677773053)) (leaf 435857973953)) (.fork (leaf 140204713140347) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4366867)) (leaf 55056939)) (.fork (leaf 22541129293829) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 138003407790235) (leaf 681)) (.fork (leaf 1010224360840251973481320841240) (leaf 466060649233))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 139104664461493)) (leaf 53330676293649)) (.fork (leaf 95115071037453) (leaf 136904298930389))) (.fork (.fork (leaf 70927023808577) (leaf 1168690358751333830316596461656)) (.fork (leaf 437603017411) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 130304812884013)) (leaf 5218380)) (.fork (leaf 18143888236565) (leaf 4211027))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 103915459813421)) (.fork (leaf 137997233119347) (leaf 123710025179345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 1084509830141125496230477217846)) (leaf 52822711)) (.fork (leaf 1178595087991454503741959667804) (leaf 4456863))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 1228113899115955198962762645616)) (leaf 44535523156043)) (.fork (leaf 70927023611969) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 137996964618331)) (leaf 931005867666333555936184696888)) (.fork (leaf 35737416622125) (leaf 4243757))) (.fork (.fork (leaf 48453926946) (leaf 130307497681093)) (.fork (leaf 69826572574767) (leaf 2698708711537573147103288501221146424141955106))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 141304224686305)) (leaf 955748349207967563039883952259)) (.fork (leaf 4473267) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 4276581)) (leaf 113811198828687)) (.fork (leaf 1223161534459014884902752075886) (leaf 132504104607917)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 53762445)) (leaf 911196409186092209084383756336)) (.fork (leaf 58384693) (leaf 132506789404873))) (.fork (.fork (leaf 135805190037703) (leaf 140202699579551)) (.fork (leaf 136905372803303) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 46574649350)) (leaf 69827243532351)) (.fork (leaf 42686259806) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 4260137) (leaf 53332287348761)) (leaf 55433817)) (.fork (leaf 4497955) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4473303)) (leaf 56892171)) (.fork (leaf 641) (leaf 141304224751857))) (.fork (.fork (leaf 4538769) (leaf 62129722466349)) (.fork (leaf 141304358772929) (leaf 4473305))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 649)) (leaf 51944013910)) (.fork (leaf 58384725) (leaf 4571551))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 472369652513)) (.fork (leaf 100615985488007) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 132506252353737)) (leaf 4440493)) (.fork (leaf 4227417) (leaf 47782756376))) (.fork (.fork (leaf 56548065) (leaf 4358465)) (.fork (leaf 46732801122309) (leaf 70926621089889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 1267728283084220674327277469824)) (leaf 87420906365063)) (.fork (leaf 4227457) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 132507057823917)) (leaf 4301323)) (.fork (leaf 101716972740661) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 5021876)) (leaf 653)) (.fork (leaf 58022805) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 95111044505613) (leaf 4227441)) (.fork (leaf 1119166712108040132263515553860) (leaf 85214097530899))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 53331750395921)) (leaf 4260161)) (.fork (leaf 99515801968661) (leaf 4424081))) (.fork (.fork (leaf 4325659) (leaf 55827081)) (.fork (leaf 35738356211759) (leaf 4211043)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 140203907735783)) (leaf 671)) (.fork (leaf 95117218521101) (leaf 472235418401))) (.fork (.fork (leaf 88521357598865) (leaf 4440451)) (.fork (leaf 40134925950981) (leaf 139103322218709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 454113813233)) (leaf 114912455172233)) (.fork (leaf 96214716899367) (leaf 55990941))) (.fork (.fork (.fork (leaf 51809779796) (leaf 33538661785629)) (leaf 57269049)) (.fork (leaf 4506001) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 53331750412305)) (leaf 95115071070253)) (.fork (leaf 4432411) (leaf 54319569))) (.fork (.fork (leaf 70926889525313) (leaf 66528440164439)) (.fork (leaf 54303183) (leaf 133605898084451))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 4563499)) (leaf 469282267927)) (.fork (leaf 1079557465668652625655670014100) (leaf 139104127590573))) (.fork (.fork (leaf 4407775) (leaf 990414902064898750246649135120)) (.fork (leaf 1228113899115955198964373258352) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 96211495673899) (leaf 70927023824991)) (leaf 4456945)) (.fork (leaf 1188499817268455153417153937504) (leaf 4243797))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 128108608643239)) (.fork (leaf 98) (leaf 57990033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 53286355050)) (leaf 134702322458677)) (.fork (leaf 42334217707533) (leaf 4243789))) (.fork (.fork (.fork (leaf 455724622579) (leaf 66528305913909)) (leaf 4227357)) (.fork (leaf 96218744217647) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 990414902064898750246649167888)) (leaf 140200686117039)) (.fork (leaf 66526426865689) (leaf 58384657))) (.fork (.fork (leaf 140203773452463) (leaf 742796666782183246296282071052)) (.fork (leaf 51129237069845) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 822053844696854088489839919116)) (leaf 53332555767885)) (.fork (leaf 106113677861009) (leaf 39192829977))) (.fork (.fork (.fork (leaf 435992208065) (leaf 56924943)) (leaf 56351433)) (.fork (leaf 70926084153425) (leaf 123708011454623)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 66524279119897)) (leaf 599)) (.fork (leaf 114908697059465) (leaf 66527500509225))) (.fork (.fork (leaf 4587973) (leaf 43085619283)) (.fork (leaf 62129453998121) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 1218209169838954549289179250796)) (leaf 4440573)) (.fork (leaf 106115691372719) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 4563499) (leaf 127005338427527)) (leaf 1119161876109595754168954421316)) (.fork (leaf 55073325) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 141304358904033)) (leaf 4596271)) (.fork (leaf 66527500738601) (leaf 87421577519247))) (.fork (.fork (leaf 55531042021381) (leaf 4456919)) (.fork (leaf 132507192074449) (leaf 57809787))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 457335431929)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4243795) (leaf 64328208916533))) (.fork (.fork (leaf 4587983) (leaf 136905641074869)) (.fork (leaf 4538821) (leaf 95118829920301)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 125909316690019)) (leaf 473980461859)) (.fork (leaf 4407711) (leaf 4505987))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4276579)) (.fork (leaf 132507192058031) (leaf 66526963769429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 123705863954585)) (leaf 56171187)) (.fork (leaf 141304224751841) (leaf 4571545))) (.fork (.fork (.fork (leaf 470893077275) (leaf 51129505521691)) (leaf 54680061)) (.fork (leaf 53959077) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 134705544192197)) (leaf 136905372803301)) (.fork (leaf 443643552467) (leaf 4555189))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 53002939)) (.fork (leaf 72019286728707) (leaf 48934106603545))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 673482905652448238364382052364)) (leaf 133605897429091)) (.fork (leaf 140203907735727) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 841863304062557166928214392852)) (leaf 70927023808625)) (.fork (leaf 871577492225609516479488393248) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 99509896421429)) (leaf 136901614280857)) (.fork (leaf 128108608643271) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 4555265)) (.fork (leaf 138005018599603) (leaf 53332690001999))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 4292989)) (leaf 35737953542169)) (.fork (leaf 58203051) (leaf 4227433))) (.fork (.fork (.fork (leaf 4374829) (leaf 871577492225609516479219892256)) (leaf 4391281)) (.fork (leaf 4555201) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 113810124972175)) (leaf 250)) (.fork (leaf 53332555767837) (leaf 56335047))) (.fork (.fork (leaf 57056031) (leaf 62128917192783)) (.fork (leaf 5014110) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 577)) (leaf 822024830477183337389646970892)) (.fork (leaf 70926889607261) (leaf 62129856700463))) (.fork (.fork (leaf 70925010280529) (leaf 1109271653573446052925511303232)) (.fork (leaf 68727329169461) (leaf 67627683438643)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 34637770743847)) (leaf 53582199)) (.fork (leaf 4538777) (leaf 58384719))) (.fork (.fork (leaf 4276601) (leaf 70927023825007)) (.fork (leaf 1247920940039705215139034103928) (leaf 62127843434573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 66524279136309)) (leaf 57088803)) (.fork (leaf 53330676293661) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 53598585) (leaf 4276569)) (leaf 463241732871)) (.fork (leaf 70926621089897) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 58384737)) (leaf 4407799)) (.fork (leaf 128107132035271) (leaf 51272843340))) (.fork (.fork (leaf 450892194535) (leaf 452771472107)) (.fork (leaf 792339658304644129070137081888) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4292891)) (leaf 136904835801289)) (.fork (leaf 575) (leaf 44535388872717))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 4407779)) (leaf 4506063)) (.fork (leaf 4432411) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 138005287166179)) (leaf 1163737994057491022557568221270)) (.fork (leaf 4588027) (leaf 4473271))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 69827109511255)) (.fork (leaf 4456887) (leaf 124807791796355))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4227369)) (leaf 62129454227497)) (.fork (leaf 113811198697607) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 70926889590881)) (leaf 41877512257)) (.fork (leaf 130) (leaf 62127843434569)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 1010224360840251973481320742936)) (leaf 42336097181701)) (.fork (leaf 439213826761) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 40132468775) (leaf 1010224360840251973481186525208)) (.fork (leaf 950815326183454880137596502080) (leaf 51132727140421))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 30239724216359)) (leaf 454248047345)) (.fork (leaf 4276565) (leaf 97318524526737))) (.fork (.fork (leaf 140204578889951) (leaf 38655893521)) (.fork (leaf 635) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 836910939368709853920291733522)) (leaf 455590388467)) (.fork (leaf 123709622509721) (leaf 54893079))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4374825)) (.fork (leaf 54876693) (leaf 45099130993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 119311307448473)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4227437) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 4243787) (leaf 140200551833759)) (leaf 4407803)) (.fork (leaf 56908557) (leaf 119311039013063)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 35736342732825)) (leaf 53942691)) (.fork (leaf 53332690018391) (leaf 53188935))) (.fork (.fork (leaf 4292987) (leaf 467805692693)) (.fork (leaf 615) (leaf 132506789388489))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 53332287348821)) (leaf 4276521)) (.fork (leaf 48051224604) (leaf 139105066262651))) (.fork (.fork (leaf 4456857) (leaf 1183547452611514839356069757022)) (.fork (leaf 4440461) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 29139004465157)) (leaf 1143928535577245169356555534414)) (.fork (leaf 437334549187) (leaf 4440499))) (.fork (.fork (leaf 67626206978075) (leaf 70927023743087)) (.fork (leaf 569) (leaf 35736342749209))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 625)) (leaf 4342049)) (.fork (leaf 647) (leaf 44025258081))) (.fork (.fork (.fork (leaf 55450203) (leaf 53975463)) (leaf 141304224751809)) (.fork (leaf 101716973494325) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4268551)) (leaf 4596271)) (.fork (leaf 4456905) (leaf 62127843418185))) (.fork (.fork (leaf 44964896879) (leaf 4235779)) (.fork (leaf 53331750395977) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 56875785)) (leaf 4358529)) (.fork (leaf 53330676293663) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 53926305) (leaf 4276563)) (.fork (leaf 106114751783085) (leaf 141303956250849)))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 118207768879239)) (leaf 470758843163)) (.fork (leaf 4473335) (leaf 70926889607277))) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 42414448713)) (.fork (leaf 4440531) (leaf 61027123585067))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b5a5a5c2e115ad2d2656b802b04d926e64dc8ad6968f2b5c320826c968b231c56b4b438b922b5a5a0c2ad15ad2cfe3a18ad6967b10dc56b4b3b82162b5a59cc80f15ad2cde0e88ad6966b0dc456b4b3395b2192456b4b3195b20c6c56b4b2f8f522b5a596cad7094a2b62595cad710f22b62594cad70ae22b62593cad70dca2b62592cad907c22b5a591cad7017e2b62590cad711ae2b6258fcad712262b6258ecad7048609b258dcad70daa09b24cac99515ad2c6656b825b15b12c5e1f58ad6962b031c56b4b1391be2b5a588c5e515ad2c3e1618ad6961b1d6456b4b0b8b8a126426a86b7044a1fb409d87a1103e0f3403b4b098e7609e2583c013160b0cac2414ac995922b14494802f09ce0a6c154823702da18b45664b018e3a2b5c4dc89b515b52bd650b8a1115ea257c4714b03900e178c2558afb150a2a0c53f84ff07b22c0c562892915922a14541823702da2be431682d5159a0fa4154831f09ce103c124811716012c0e14d802f06c20924154811713862b8e1b48ae303912c0623d81c895f71f8c5418afa95ff08fc3688a6d14e21fa257ec7e315f721240e44af9958a24a44f789eb046e05b43168aca95ef261457b898115ea097a57bca3111c52bd618b86d309ee2414519820d15d92bce388873895e314ec27f83d9138600bc1b082490552045c540847b03912bbe43b856f04c52bb64ad895d1056116403f840a95bb2b14494823702da18b4568497f95d225fc24f88cb09ee02c456e497f95d2127c058897f04bd2bae2e68ae983a62b9e4af895d15ce09f434f877505be0834471807f14261162573c40b12b620ac5068a0f08b2238c2cb82df0d3d2b9614d836107b12b8e23d871295bf1f8c29d88490e262b7a570c151081e167c23d8adf86d229ec0e44add95a628cc4828459041a01fa56dc20f00b92b6644d8ad495af164c56ac6b9076d2b4e518825f12fa238a568caab155e2b3e1e489e70d912b364f489ed15970f2455486c8959322f4563c85d158b24a41814ac3861212da560c16f096d2afe43084b6957b08e425b4abb878a12da55cc033096d2ade47a84b6956b07ec25b4ab3896e224c0ca4ab1896e09c40ca4aaf896e0ff40ca4aad896e1f2c0ca4aab896e06640ca4aa9896e0ccc0ca4aa7896e0f5c37c4aa5896e02cc37c4aa3896e233c37c4aa1896e174437c4a9f8cf6160a54ec0570b052a6e48d85829533072c37c4a9780761be254ac8fd0df12a4e2fd86f895230b5c37c4a8f8ede1be2546c8970df12a2e2c586f895131c1437c4a878cb21be2542c6f90f760fea541c6f904c20fea540c6f90dda0fea53fc6f911ce0fea53ec6f90bda0fea53dc6f90ebe0fea53cc4b70366035253bc4b7068a035253ac4b700320352539c4b7128a0352538c6f90e020cba537c6f908060cba536c6f901b20cba535c6f90f9e0cba534c8b10b05299e15a858294cb1d2c2c14a63888a160a530c1dd0b05297e337858294bb0dfc2c14a5b86c6160a52cc583006209b252bc58311e609b252ac5830be609b2529c583059a09b2528c5830ece09b2527c58308c609b2526c583026609b2525c58303f209b2524c5830d1209b2523c58300de09b2522c47901a9290e0a780d4948314e406a4a3f8d4e035251ec3a901a928ee04280d49473228c06a4a378b3a035251ac0d508a61f1a519c0d510521f1a518c0d50a1a1f1a517c0d50e0e0cba516c0d5080a0cba515c0d501b60cba514c0d50faa0cba513c32f093a0352512c32f02fa0352511c32f10da0352510c32f0ac2035250fc7dd065d2876264832e9437192c1974a19863a0cba50bc32f1042000250ac32f03ca0002509c32f070a0002508c32f00a60002507c32f0c220002506c32f05e20002505c42b0329282607f8194940f23ec0ca4a058bee0652501c2d30329280603a819493ff16240ca49fd84ee06524fdc6ff032927e6200819493ef06544aa84b693eb065432f84b693e70ca40ca49f1832a222c25b49ef832a099425b49ed832a0fcc25b49eb832a23b425b49e9832a0b2425b49e7832a1d9425b49e5832a1ddc1fd49e3832a11d41fd49e1832a052c1fd49df832a21141fd49dd876209b24edc09104d92766456826c93af16ac13649d5852209b24e9c72104d9274644183fa939f15e41fd49cd84ba0fea4e5c6e907f527261fd84570df1271e1fd85110df127160f683fa93870fec11486f89383065408c87c6937f065440c87c6937b065428087c6937706540ef87c6937324ec13649b782b209b24dac84d04d926ce2a0826c9363086413649af875a09b24d6c8a904d926ae2d2826c93530a2c13649a78e3209b24d2c26d00e2160a4d1c58704d9268613682730b05267e13686fd0b05267613684bb0b05266e136819b0b05266613680070b05265e13680cf0b0526561ea826c932703043e34991870e1f1a4c7c9170f8d263630987c693170bcc3e349898f8e023c06a49878b521f1a4c2c7c701d603524c1c7c709a603524c0c7c7126203524bfc7c7061a03524bec7c70f3603524bdc7c708aa00024bcc7c7024200024bbc26d05b6160a4bac14104d925ce41e826c92e314b4136496f840e09b24b6c69504d925ae000807b0f8d25a600e800092cf18bc0004965860a00024b1c7950001258600084e9065d257e0008397065d2576000806d065d256e0008891065d) (q (ReplayFast.packedGroup 6 0x20ec3814cc9846e16e2663ca690aee048c3da4cc5839231dc3894cc394d629b40f44cc1847a219c31d8107082e09e42a38b03071932fe15d894f150d32f6522878c997729a41d58789031132e60b288b8986f0cac3e14b0985aa30fc0f581610526008c2ad880916121b345818c3695cb2aa455783c915ca0aa265bc6a30589301e60387c2996b0d3c1734cb3950a2b8c1544c7f94ba058c64b4c8190ea2e64534891118fe3202658cc05001532be1118c6d960a252260cc9c318312bc65788c6c94ef146c1374ab3900e2acc27f8a7707b132b6366810699570d3c0554a77956229da654cb5b103e16ba53bca7713ce27a436482a9177e31361b08237053529de6268a76994f2d4c4ab4ca5884a0f042a98793159d2f3e4038a85150606dc32183d909fe2f3a651c8170e9e22ba62fc49118be2f125e7cbcf055225040e488d1194319b41094c9f8d6e03ba64ec1cd107608145ff84ef142209e264dc29d001227ca64cc7e309552f762798bdc992f29a45cc84fd0f6932565358a6d0ce9324e5d3833095bf270c60c831f0bc60fa425582d5189a2b7a648cba712ad323e4a080b4991b27144f985e70a36067a645c4a7034132262378702990f2bec2554c3b987609e2642cbb90d81320e2a387270401311e62388069903244443a848898ff2fc42bb4c7d8fa21c242594c7b814e0f2456285b898f31a5c5b54ae1884a1b243c983c095a3124411b829b0c860d8421282a90782154c3c98ad098db103c56e853b06d229f46364c69989614ec207831f0bc60fa425582d50fc631a43544c63974e318a607c4c5181d2bae0c78aea987b30f400d4ac9959215aa60ccc1915c130fe61f825895bb2b742cf4c77983211ea565c4911595319663287fa979f270c5e74ae39832270c5714c7591a225041544c7384f231c6277869298df0cac2764a07976218f450381bc98db0aa44038c6b86c2311a634caad15660f2415488070aa619b4212894111a130ee1c68c3a98cf1e841e64bc5950a2bec5e282a898cb1b243c986c498c7277c4f18002945f2e945174c6186561772626c9ed155a2ac41e486c9189a201a62fcacd084a190c1ec89c315be13fc4034acd89220f042a98793159931762128acb8782154c3c98aca98b72e7c33c4c59865622aa5acca2116b1312e5e282a91556201c27f8c4b0791315e36d873898ab04ec03b8485047a105c31d4a77956629dc1544c53890a105a628c7330d0130be31d8c2e989f094c46c4c4d977e13fc625c55307b210943214c498cda1aa2623c3d909fd2fce5f98888988b2de43fe4c15959215ac60a4c43869e0a32620c8dd123930fe4a38c3d85062b760a88c1998320924564c02f15922b7414d4c3b8a8e041c20b8c398c761b32612cc250a9930de31d8c35871a30ce2a3841698632bf43d98038985f08f403b4c2d86c22b1c0534c2b90f61d12614c4a70c2d309e47c8ad70be9309603087d102521c2425983ee98470fbc094806098430d3c0a94a77955a0f24572c807158a2b9427f4a2f945e29c453b8aa50339307e072887e983b1aec06685171241306e38984aa9833045c4034c17869e0c8260ac4ff100d304e072836898232edc2064c0f8afa2bae47481f10c460eec5754c0d827601dc42a83cd18171fb43d04c0997b2194a603c32b1029301622081129807089c600c7d1034a1c243df4bff92b620ac205897f083a1aec4908517019a222406e87d097fb27d41cc4bfb8fc226741404bd197a2238a5fcc6bb0fa2248406e8517111203325fbca0d08b12fd627b86d304bd2fce06e87d097e30cdc093882c97df2edc425857512152fa65cc8a5f022a2fa256ac80d15a92fb65088a1515d92fae43d81aa97d3058c3da4be78226110428a4be5869e0ef25f1c4f315a92f8643d833697bf129c2614bdd8e1a2b525edc2bf17b31ccc0e24bd78bba0cac0094bd5867611040054ad38656252257acaf515a52f4e46584f697a324141064aeb83161fd40bf8aea979f29fc5418bcd86d2072442480e497970f241548ac517930a6c1b04bc7977e1b22571ca7f15062b8a5e2c23705360d841ec84ff100d2f0e212855307912f060e680a90f421fb435b891d11ba12ac29d8afb081e0c7c1f4838d0a8e105c31d86cd020e09e25dfc9290c592b16562816c958f2b1c04f4ae981622ba2573c81315cd2b561158ad4977b026c45a4bbb8b660a525dcc72908312ede07887ee976b136c0df4bb386b200a25d8c9390c7d2ebe18a87a4975b126c0bc4bab90d615725d4c23f0da12e9e1e880ae974b23142e34ba385561d025d0c43502112e7e1b78040973b24042ff4b9b88e2050a5ccc83f0a5d2e5e1048698972b0e7c03e4b93898e06ba5c8c34100292e3e4a18646971b21dc2b74b8b849e1b8a5c4c3df01792b660c08ad8970f21cc56c4b858ace2b625c1c24515b12e0636c8ad896ff18742934b7d8c3a07fa5bdc61d07352de656c83b50b0529a65348ad896ef135c56c4b75804a2b625b9c93515b12dc61898ad896df1e8c56c4b6d82ea2b625b5c27b15b12b5e56c870b15ad2da656c840715ad2d9e56c80df15ad2d9656c81ad15ad2d8e56c833f15ad2d8656c864515ad2d7e56c831915ad2d7656c86c30b052d6e2c68ad896b3187449e4b578c3a112c1974b558cce2b5a5a9c37715ad2d460238ad6969f241c56b4b4d8c0a) (ReplayFast.packedGroup 6 0x33de33b89ad0e5e1f144eb83c7182133a65848a3516060e342a3818b142203bc39386b70f42247405488dd039a1f4416a852b0e122bde6748af698d73364696873915aa1c345548a3514222bdc16a8d2909ee31ac4038cf7179e0fe45658d2d15ea0c5c1e9810f06e628d45088af705aa2b54386873919ee2f3c1fc89ad171a339452f8d2909ee31ac581838d0a8e337c5368a6f0716317c66c8d2d19ee1ce451a8a1115ee0b54581838d0a8e105c5798d2d0e722b543868af5062e0f4c0878373146a284457b82d519ee2f3c1fc8d2909ee31ac5c68ce514be110c581838d0a8e29b453789750dc2354c03b83cd0f421fb439386b7123a23742558cc117461fdc100810d0e5a0ef41a7865b171215ea660c73913ae0e944a68cc495e71a3c18889330fda0f3435b8077123a040c46e8cc50955317e62f868f12ea275c370840d15e6354c5d187f7177a1e6403b83cd19821e8441d872719b6080419b810d024e21643964acb8d922efc11b829b196612ac46e891d0d6e1fb43d08311079a1a3c03b89750dc2354a62fccd91a5a1ce43868a3514222bdc16a8bcf03262c0c1c68547082e29fc18889330fda0f3435b8077123a23742558cc5163a2d543dc89d30f6d336e2218b790e06058c66d4acd8e72110c5bc8a6d14de10345798ba30e5e2ef43cc82010e0604340b1872d182e336a5e7cd3519b234b44d689f5058221fc5e78425150629fc2488acd18be2b2c62584ab0716237448e86b70fda1e8418883cd0d1e01dc4eb86bf039230444248103182533de69a8b0919b22b543868739135a2e3457a831707a6043c1b98ce514be110c4fa8b79146a284457b82d5058221fc5e7842519be034467b8cd91a520c5c1e9843d0886297c5c68af5021e0dcc6728bd70dd62aa451a8a1115ee0b541968bcd1a5213dc63586e10a3a3444196826b01a22e7458a8ba7171a2bd418b83d3021e0dcc6728a5f088627d45548b79146a284457b82d519be29b4535889f171215ec009833b065611042ee800b03d232545d584491766029c6a88b45169e1b246928197177e278c6258bc110761c0c0b18bbd19b52f3634783110fda1adc48e88dd09562b8c5e28bbf0d922e240688b9d171a29b4535857b00260cac2ee81e9192a11245d98d5099ef12445668c5f159633dc62584ab071620ec46e891d0d6e1fb407783110d1e2f3439c89d714da29bc2068af30fee2ef43cc85570402029c08684490e5a35540058515197a336a6aac4410a9d2f5e0688b9d171a29b453582dd0e9e15ec5eb81e89aa7275c44286bf074935460538b45169e0a1c6928a0305f9353e5c7857b00260cec1958441090614544578a410f1934464ba8d109a9b2e6402e822d0a25352e5d9872495e32d6c5784d0d9a5213dc6358297031533de4fa8aad09222b3467b8c4b1a1935265428a831909351e5ca873e9a8b2e542194d4394ce2e341d382850af53506533894914d20bb408a8d2295a72b4c3e14cc19a5e33040e64d3f929234f619586ce9a770d5411e4d3988d61fb433e86b692b72d5c1a7875097ef165c13e895d17ee256a65cc6ef0ec20e4c65c4d2f80462b161498161183307ac61fcc3f018a0c7c60c829b158a103c697853a981f303c3e84d37863e0fa269ac6191a67025c698c4d51613126466cc5c51a5b34b41ce8cd895f704fc638cc7115f633c45844d2f99e20b52638cab315f534b601f869306da34b25ffcbff0d2613bc50b827892ff062c507897e97ff062c5078bfe9a5b337c13c4ad18c862b442124a15942a31c46964a15942a09e2506c18b141a25fe4ad841d12fd34b60c58a0d17fd2b7e4f489f115bd34ae5dd8268979b2a0c53f842f179934a65f6820d142e24144af88e29a4f28444ad897f083a062a692cb4f050e122a691cb990aed34865378a6d1a3f2e8426f4af1974e29c4535811b170a1daa60cc40f18322bc44034d1d94ce2edc5c68575013a0124687857a9a37163c1934cf193e227bc4f58cf09a332ef43574ae995d2097a512ca23144a14f2662ca7f150633141b44d17971e088a68acb4701e626a40f74d138716103265bccb707452bae06e8aea9a2326e458a86e103cd343e61581aa9a1b2f0416a4d0b8d6a2d8c4574d0997220112683c9050a65341645f868b1345340e417845f053a0f0c10e875d03de01744c9898d130d340628d845e99ff205c3b883b299fb1d5c48e4cfb8d6e1fb267cc99503e530b661682a8981702a435b8c0a99ef27ac4f78aca95f714ec207831f018a07ac0b082930046156c404873b0d9a09e431d8afb082e12ac2a385e30719256e205895b105533d65dd877f0846334a679c9c319e3312c677cae5178d33b64d687c502622c7421781f304761032568cacd15a133ae277820499d30a5c2598c2398461532635c3170da6097a659ccb318d62bea673c9d506a20382672ca330b6a0ee42f4814715d92f265348b990f692be64f88af917920aa2671c757123a1adc3f687d10f421c240548ce1839a14aa66fca1117fe062a66eca69173204544404cdb91021c0a567c065164e1e3a562cab1155a08dc5628bbf159d336660787d099af110419d4cd58d7e304256dc9b9173226a459f841515b5334e1fb8b65111933465cc8b470fbe2cf42894c17982e0ef2667ccc317ae2bba5f5c33717d62bba628cc51038933363868ad49997))) (q (q (ReplayFast.packedGroup 6 0xda416a8add1a6d303e1b4803915ba194260dcc1b06d1307e60f83689a670b542358d3311ba016261ec2d5007230f41f44cad85aa103c69b4c4198820b5264fcd3505820b52698cd31044a04ea629c13b1832314a584c201193e2c22562c2790d1e2b141aa8cac9a5f09e403b8d2f10ce041a675c2790e0633ac6074c3984f230e40834c6598ca0f22664ccc9014d30fe61f850f08d539c633e846a9a771a3c03b8ac51a7539be34780771a5a24cc1e64e6d8d1e24cc0544cd999b20c443474c6780ee319c6964ca1900e32840e44ac9900e1ce456484fe989331244034e6b900e01340434e699092072263bcc770391399e01c840f0ca1322601c87e30f6531c66388c88938b1a8c47089c493471a8c29089a29ccb1a8c1d14e638d461d8a730c51b0bce2712597c51b06862cba72fc51b03ed397628d890e9cb7146c2bf4ab5824e1da455a4a87824e13045434c79824e31e272cc1270bad395e09389589cab11042e181049ca711040d48a8694b7110407c8a5a92c3110444e896096af11043738b569ca311040714e4f8882254a726c4410f59392e22080369c9311041744e47865616544b04e4586560bfa721c32b0441390619587aa9c7f03243ec8b2e9c7b032409b89a2930f03243c189869967032415e8cb29c7703244724e39819217ba4f9c8b30f9a27ca71bc8b31066268a5fec8b308d22ff271ac8b308fd38ce45982109c6322cc2f54e2f897e19ac6c14e2d897e06145ab4e2b897e21a256ac34f003e2b52714c34f0a3e2ad2713c34f08620412712c34f05ce360a711c34f0e1e2582710c34f091d387e1a781b49c3b0d3c0bd4e1b869e21f270cc5bf0eb6271270bc5bf005938562df88249c2716fc3794e118a4a0cd44f94e0f8a4a005c5974e0d8a4a15144c34e0b8a4a07f45fe4e098a4a208c6594e078a4a1bea702c52504cd380e29286069c03149408f4dff8dd609041574dfd8dd60f4c21e4dfb8dd6232c5734bf791c617a41b981469a0f238c2f48d0717ed37e63998831156937de3998011150d2dae399889916d537d639984eb14b537ce39985db16ad37c639987729bdf1ccc1ff4ded8e6617e26f5c76d17f937a641b8bfc9bcf1a345fe4de58cc62ff26f1c0d713e537860cf89f29bbf12f44f94ddd87da27126edc1b1165d37661658b2e9baf11844d14dd5823a32ca6e9c44d196537463a98cb29b9f141c6594dcd8a3a32ca6e5c84f130d37260ad89869b8f12044c34dc588262b526e1c135156937061678ab49b7f119455a4dbd8fa62a1a6ddc37d1b0536e64868d829b6f012c6c14db58f4e23426d9c1b710fd36c63d080a89b5f0f4c0874dad978e312a657cb8d0bba0f8c00984430961333e5ce8cce99472e3c6514c7f971e2b5c5b28c7f09fa32ba692cbbb1a49339e5db8ce699532e3c6544ca7974e329a6d5cba7000536a65db890a9b4f2edc3344da5976e18226d1cbb706f536865d8805e9b3f2ec417d4ba197420a626cecba1083d366e5d0872c9b332eac1284d97971a12c26cacb8d110d364e5c6857a9b232e343de4d8f934a209a6c6cbb30b59362e5d180669b132e441ba4d87975608526c2cbab02a9360e4c4877a9b032e544054d7f972a073a6becb9509e135ee5dd848a9af3277c0eb4d77974e119a6bacbbb0de935ce5d3876a9ae32e9c09c4d6f974e0b426b6cbb10c4135ae5d8878c9ad32e3c1d94d67971e02526b2cbb109112ea65d484ce9ac72ea40dc4d61973a0e226afcb9d123135765ce81e89ab72e7402a4d59971e16ba6abcb9d0a1125864b08408997b2eec4924bc1977a0eba6a8cbb30f3932565dd85809a232eec0694bcd975615ca5ebcbb1126d304e5d881bc99832ec426c4d5397620d5a579cba7032d317e5dd82fc99cb2edc0704af5976e132a635cbbd1035336e5d8863c96f32ec40134ac7976e1c42662c9c70f6d2b365c6885697c72e8c3e04c1597421b5a64ecb5d00f133565ce867495ab27dc4964d4d968e353257eca73175a210265ac98908da2dcc1dc816309fa31fc3bd8cb50641348e5348d229a2b2e6468a4cdd94c63372659c9b903cd325e5b98c9699872e746614cc79732331a580cb991601309e5d38c2699a72eec6694bcf971e342a5fecb4917f92b3e5dd8ace977f2e9c3e48b2d09712fee5db8bfa97d329a45f44ce996e631fa634cadf18d133de5348b731a452b8e5718cf7095633a41004bc5976e0b92571cbb70f8a2aa45718bc5177e1b245e78cb315fa275c35f828107162b5257ecc0f19b2062c5418afd0f8a33540548c9d179e2aa45718bc5177e1b2460a8bb7146a2c0c1c6854717c61a3c3868311135a0e2c52f85b50e4e2b344e98cc495ab1c3456a4cd5946a2c0c1c68547082e24cc3478cb3179e2edc4eb86bf099626b43868ad499672f3c5548ae3178a2efc3648a3516060e342a384170bbe2b5438689ad196602a4499868f13ae3352659cc0f19b22ef44038cb3158e2aa44fa8ae3178a2efc3648557014e2e0452f879915062bf43e88c15176e2de45d88a3516060e340c581cd193a14ac66d87090ca612cc39983ef084e04a4030854d052e31ac57a89a513ae1ff434787db15960c4257accd915522b8c5e28bbf0d922b542da8a5f0e1a26b42ef8bcf15062bf460a8bb7146a2c0c1c6854718222b3435f872706221a3a565c13b10aa1fb25e7c1031989) (ReplayFast.packedGroup 6 0x26a47c0c0f31d293dfe6238a85189a2b945e38ad111e22cf46a689a919993df66238ad111e22acc581838d1a523c147ad8443022a3df459e8d4d135233327becb0d1866337c6388ccb039a36c467d8c251e6e3d8c7364f7b9eee311c5598f5916060e346198ad119be34a47bc8c231e0a3d6c7658115199639b40e64f79822a3c5a7accf59135233327accc471eb23de456888f109a22cec74b4f7988863cda7accc4715a223c45598cf11a52310467d8db1039a14ac63e8c231cf23c140ed8dfd167a2c3474b89fd1b9a25d466c4ecb8ada3dca539c4431e6d3d6e6948e7903b637f27bbcf771eb62eb45398d29146e076c51e81151d96321c2f1838d18662a147948f271de631d45d58cdf184a31042958c71137a2be476b8ee51b6a22944958089111e30bc7388ecf16f22bfc38e808d1eb2315a765ccfb1b62073429588d31d953dde2218f2c9eeb26a46664f73961a25d46e64b6993ba379252dca7114d6002c3298a5b17b22d9c5b48d729ee32c946e64f59989e0d4c7aa4f5b990e178c1c68c33175629c45358f5b039a36c467d8a35146e076c51e8c411dca039c4958f2f1eb239c27b7cab1155a3db67b48c4c9eb7321c2958c2519f636c42958c871a5228dc0ed8a3d1eb63b2a7b4cf6917953d9666f8c2519f636c476b8a3503b631f47a28f64984b28d46128c409ed731ec6648f6993ce2f1a7b3c9b115e93d966208cfb1a5237f45fa8b0d19b23d8e4ba88d51b993d864d487f11d293d7e268830b1ebb2f1c5e14ecb9d9637f27adccdf1dae28d45d58a7114d6039c4958f2f1a663d666138aff18860d927abca8314fe3cea7aaca6d14d6358421d8d569ea704c46808f4b0eba3a5a7a8c3531e253d3e5648c831e9b275c33b8c109e971244268830b18b93d266438a8314fe13441858cf318ee306a7a3c52b1882302e60581cc9e8b308c73c4f43942e2fb47a0c95f17ed3cfe73c8c7d18453cf64e18c771a6d2b4e52e8b750ff2168c6958ad31e393cee4e18f3998ee306a79bca831dd93cd66278b8919853cce6118f319b62338463e4f2f96060e3466f8d3115963b9e7738c409de73ca45418a7f1de53cb67948a831cd23222795c9b1078e2bd2794ccdf19fa327c67d8ee69aef29c45358ad91aed3c9e6d98a8319413c965198a311be53c8e53d8c1a95bf2b7c572853a9e4333c429d4f1f8baa13446f24f1d890e3a3a78dca8118ed3c661ad8e929e2f31c463e4f15946a38a24bfcb1f154e0cac12580b8941b349c506897f1be53c4e6888c0717893c4673b8dfb113e2ba2787c799037633ba606cc6719f628d46204d87992236ac6c383f505d6384c5d24d87992236ac1fa8d8698ab39dc5744c199832069c32b8c549a5b34b400784af18192c2e5858d2c9e1b39e45734f0b98ea3122775cb531dd53c263a781e31e0f2b2c6334f059cf22fd2781c9d71bad3c066198db11cda003c5654c9f946a327a77fc8051d4d3bf647889dd0baa11cc6f28b271d2d3bee2b68bfc9df32d547534ef78dc225d41d24ef595aa0e446b54ca589223292779c9c31de339a460f4eef978627b45e34eed98ee399a775cdab194e0fd45d24ee997e63072773cdb11dad3b9661c8d291d9a24fc4c08e749dc738cc1bc4c65989236d676089f113de27ac6da8c7515562abc6324ee19cf226045734edf938226ec7638e6c9dbb26ec4de8c130cca330276dc9c11376275c23b4ed9930239dc5744ed7839a31cc2958c25984a3b1276acd291bed3b4e62b8c4d141f283c5e54ed18a563092767c9ef13d6284e6648c7b141f2aa45e34d079a0e283c2f48603028d283e5078a1315d93b3668d8cb89d97309473c4ec9883611b46c88b071a2d3b1e0a689a1108d3b164c08d0c9d8739e45fa4ec193de27ac2488c5c9a9f2ec440b8d4e990329945d88c8099ff2e3c5b78cfe9d7f2d1c5cc835b0a252fbe54e8a6117dd331658e86a3001a331275ecb1d0a36252c6624ebb963e146c338860e988b27d409388c118893ae658f80c9103a183a75bcb1f1166140c3074eb5963e16fc027860e9d672c74292865519893ac658f85250702183a757c9f50e66109c6224ead954e1ccc36f80b89d572c740d18cc49d532c741918cc49d4f2c740c98cc49d4b2c7c0f0860e9d4727d40508c449d4327d42de8c449b1f17846c74d0b83b62e3c34e846d1a1534965a28d2499eb0f2c3c08cf499772e643a38cba9d3f2a8c5dc8234990b2a8c6424e9d95462ee40b54c5b9382316a74dc9e11772128274ccb47173219fa74bcb471732017274acb4717320e3a749cb47173207ba748cb471732144a747cb9914d212b2746cb9914d22202745cb9914d20622744cbb5069529d65d78a750abd3a1e5d68a73041529e65398bad0d352e7e5378b9f14f209525d2cba512f623ba5acc977088213745ac4e8592ee1ccc1af8b5896ff2e6c5358b7e96f72e6c5358b7a96fb2e6c5358b7c9d07269410f86b29af32ccc28d81111af132764e3812710723272740c9c7088214a464e4e7f938e0cac1018c9c9cfb271c3998691193939ee4e3813d19392bee3e881a515f6163c32e4aeb8fa22bac0d24d1b8fa22bec68d4cb99972062a73cc18b052e0c5a73bc18b083a127a73ac25f0dd6158c21e4ae784be1bac3698ae69ce7097c2b1810e991f0aa46478738989b31341544d3786d200e438987b295bb)) (q (ReplayFast.packedGroup 6 0x33624cdc9991efe3e6c4c08cdf1f2728d43a38c0b9882302c6654f979b6207324cccf7f1f3625f47bb8ba317562b4c49f8a85142e29c45358bed190e2acc6238b0315a20e3461989991efe3e5c61187471e2d3e5e7bf8f9b12fa337c50b8bed1cf236bc3a38bf719963e5c0e649999e6e21440568fa7184631f478b852b039a36c46178cfb146e28f427e8f351002023457f8e710c66217c4958c2d159637fc5c28bf71ae625b458c8dcc9f4f3ddc0568c4715a23e6c4be8a1717da39e46d78bf712da2c4c6e64f7f9f3626e47bb8f29150629fc7bf89df138627947798f3118ee311c6118ad111e23e9c7ad8443161a2cf469b8dd902ee266474b4fa79efe3cc46118e791b5e3e6c7798f571f1a2acc4be89811eee285c5f68bf70e4630345d18bab1f4e3e4c07a8b089eff3dfc7cd8981133628d46208cfb19b13dfe7bf81cd0a563e6c4c0899b146a31047bb8f811eb23cb47ce8ba309c62c2451c8c7d184528e65d58a6d14de3d6c51b8a3d147224ac6cd8d330462316457f4f7f9f3626044cd8f771f023d6479681770bc60e346198a851e523c9c63a8db119f631045568ab1194a23c47bf8b251eea3a5a7bfcf631cd93d664cd8f9d1eb23e347bf8cfb1e663d6a7c0c4431f39266e7ce8f9b1eee2a146438c471eb22b446268ae511e22f1c2218f3702ee02b44cd8b251a2a33324cdcf631b9a2f744cd8f809f3b3e6c4c08f9d146a3e9c7cd89811f3a3ddc7d08a35188207342958f451f4a30344be8bed142e2fdc5d18bab01ea3e4c5844fa999f633627d3cc4119f633627c9ca6d14de29ac51e8a391f253e963918f769e8b36bc63e8f449f4730ac6d44fa1930236c467d8a3518813b965368a6b171235727cecf9b190e311c5688f771f3a3cdc0bb80ad1ee23d0c6d78f911cf13dc647889b312da3dc474b4f9d990e3e6c7ce8c8715662c0c1c68c33188e2b447cd8f7717462eac569893f14e229ac6d88cfb102e28dc51e8ee5147228f451b8db119f6321c5598b03071a30cc7bb8ba317562b4c49f8a6d14de174c7a18dff069a39c457f808d1aaa366c64181c11cd93b966178f351002023457f8e711f2e3d0c6ff87971dca2b2a7cec1cd0a5631f46118e79102e3e727cbcc8715662c0c1c68c331eee2eac7cb8e6c9f3f2c545654f9d988e2b444788a85189a25f46948a1717da36bc6fe8bf7161a2cf44d9896d1b9a3a5c6a689fd19dd3e6e7cd8d291e0a308c7988f9d1a523c147bc8c229f3b2b4c49f8f9b1a523c146118f771e523c9c5428c751efa23c47ce81db088639d47968b3d02ee3a5c4d48ccc9f3b2b4c49f8f9b1a523d647bf81db1ce93cc67798f571f1a33ec7984f65988e33c45d18bab150a29b45388a6b02d208cc42d8ac91e6e3e346068f35100219846138d31050e1e5c6168d3316ea0bb41a98d5719a6344415f87f9170237e27ccc3531aad3e6e569893f1ce634a47828f9b1f32321c2f1838d18662eac7bb8f431eca39b27cdc1cd0a5631f46114f65947228f46d88c870bc60e346198ba314da29bc535823301ea3d946174f999e862acc6948f05184631f429581cd16060e347bb8bab1f2e2acc581838d186634a47828c2318fa14ac73681cc9f2f28e451e8db118662e8c5368a6f14d608cc07a8c2f1ecb320c7c9cd9b046231845c48d5c9eef3ddc7ca8ad3127e36bc73c8c2318fa14ac0e68db119f63e4c40b88d31bfd3e4e7bb8f7b1f2636bc51a8981188239e47b28f371e923e427cac2b31e853e465428f291e4e31d46118f7d11e22cec4d78e969dcb309c5d68f731cd93e4e6948f0518463e4c7b28f771ef62b4c5428f291e4e31d46948f0518463df449f8e731e8636c467d8b89111e2eac5368a6b1dca3d947bb8f7b15a62a147948f2718ea34a47828c231efa23c449f8e731e8626cc36e8e75102e3cdc7a48b3b1d2d3b962f18c25071a14ac6198f8d146a28dc62089bd13762be43a485d31dca30bc40b8f2d16f22ef420a871d1d9e315c5bb83531ac20f940618c291cae3e427c9c1cd0a5631f27c8cd671f1f2b5c6884f8d99e22acc6204ad39a3632e27c5cc4119f53d967b28c231f1607342958c7c9f172a147948f271eee3dec63a8f6518463df44478bab1a5236c467d8f8b1b623ddc7b28c231e2e2b4c1598f429f17178c6128f8b18e226f44c089bb19e23b3449f8a3b146e28f427e87471cea3cb4495808916f239c47678bbd15fe2dd43568c8b14ba3a3a7c5cdb119f628d46204f898aea3672569cf771ef6321c68d8cb9127e2acc581838d188e33ec5d58a8514e229ac51d8a37147a13f43a38dff1e6e039c4958089159639c46168aff16ea2e1452e8ad30d5a169c6458bd91bf23a3c55c8c2694e712541a887eb14253e1e33b8ce49efb3ca47938ad11b6a311c63e8c870a5607346d88cfb18822ab45588ca49ecb3ddc73c8daf05663d0a7bdc9f11de63d5c5598c4119f636c40e6852b18fa308c73c8daf05663d0a7bbcf29150629fc7bb8cf11566311c5688f7b13863d5c63b8c4119f636c40e6852b08863d9469b4f7b9eee311c5428c4d1ef62b945e38f7d18463e1c7bb8cf11566311c5428f7b189a2b945e38f7d184631f429581cd1b6233ec6208a731eee33c45598c47150a3dec6268ae5178e3df46118c7d0a5607346d88cfb18822b444788f491f0633327c3c1151e2d3e164eb8c109f07) (ReplayFast.packedGroup 6 0x3dc77a4fc58de2299c5c685b51a9d3f0e4eb8c87188e2b443e28a8314fe26b463b8c1b100a2d347538af5158e1ebc1c58de519e53f065a789d707ba3efe31a8de496232eac6d88c8715662c0c1c68c33188e2b4413588f1150a3d5c62689a91ef62cf47bf8d4d185a2f1c339844915ca2b2c61789fd162222146534fbd986e34aa7ddc2851b293dd65608d6a9f4b321c5648ccd135a275c6238ad10f8a2a0c53f86bf1e6631dc60d8103031a344c75389f919e53e766668c8715662c0c1c68c33188e2b443e28a8314fe36c46178c830cee31dc7d68c1a9f73299c7c4809d02ce2f7c6ca499d933a3ee4569893f1f3a39cc36e8f429f3b321c7ab8f37133a31f429581cd15662c0c1c68c33188e2b443e28ad3127e34a45428a6d150629ac53f8e731cea3d0c7ce8bbd1f4a2b244eb89b702d22bd47998bb3171230bc63b874f1ac2306c15f8805185a0a2410b8df89f3b25bc6438f9d1592275c0b48f749f73321c5598b03071a30cc63e852b1cda07327d5cfab18993ede6458fb582c63a327d9cc87188e2b444788f57150a31347878b3b1d2d3ec615c8c2c9f5f2d8c6914fad93a6040c6084fab875611f47b44fa5990e311c56888f1150a3d5c62689110efe3c5c61689b31efd3e862ab863519dd3cce6438c4715a21f145418a7f15ea040c79c4f75990e311c5688687136e2e2456687c5150a3d5c6268bf7199a124c6728c111e1e2ecc1878f17185a33a45b982b912922c1461b8f8f1ab131662a58d9c9f3b25bc6438c7d0a5607346d88ab316060e346198c4715a21a1c5368a6f199a26ac7ce8c59159a03d41198b89190630bc3a78cc30eaa2f942a5810d1b35316653089ab190e31f429581cd1b62311c56888f115662c0c1c68bf714da29bc5c588630e6a1cf464185751b3a059c42c8c8b185633dc6d48f17134a2d1c51cce911646375a7cec9ab17461a0c566873d1905282e2178f389f531fe4738499d9a52308c7824aad98fa14ac0e68db119f631045568ab11eb93d6e05d89d51bc93dde24a835119dd2fde4698bf71eee3d6c611899d1f522fdc7bb8f5b184604546128a851e523c9c7988c7508863e5c7968c0b1efa23c47b18b251d2e26a4666499d8bc60e346198c7d0a5639b40e64f9b946a3b9a605c98118fa14ac0e68db119f631045568c0a97ef2fdc6438c4715a23ea47cd8b0d1ec62f745598b03071a30cc4788f7719be04544ce8f771f5204546438c4715a23e6c5868bf71ec62acc581838d1866337c7a48ccb1cda07324cecf7b199639b40e64f9b97ee321c5598b03071a30cc6238ad1111e23c45428f57189a3ea47bb8f9b1eb6308c63e852b039a045478b8f491f06354c7368e9991e23d8c5968b251d2e3a644ce8a0b1e3f3c7c6774bf79eee110c79b4a378ada2b927b2c49506a23d727cac08b02ae0bb47b54fa99a522b4c49f8f7703b6234c73a4c0b95623d7a7b7cf6f1f013b9e2f1838d19be2c246418ee69f1329b4537809d1f113dee4d48b3d1d2d3dde7bb8f7b1302302c51a8c411f513dee6058f9b1a523de47a18f7b146a1d1c7828c231f2e3cb47ca8f65039a14ac63e4f95950a3ca47938f3118ea3df44478f9318823e527d1cfa310b13e5667d8db1039a14ac63e4f7b9ef23d0c569893f1a523dec7828c231f2a302c40b8f65039a14ac63e4f958e9239d27bdcc0b184a3de47a18ad3127e3ca47938d29150a3c147bd8c2318ea3e5c7ca8d291e0a308c7be888f146a3e6c40b8f2d1dba310467d8db1039a14ac63e4f958e9239d27bbcf771302302c51a8c4119f636c40e6852b1e8a3e524cdcb150dc237327bbcc0b1f363ca47938d29150a3de47a18a351e0a308c7988c751f2e3df44478f771a523c146118c0b1f2e3de47a18ad3127e266c42d8f2d102e1d2473a499b9a523c146118a851e523c9c7988c751efa223c7cb8a351f362b4c49f87491cea205c7968edd188233ec6d881cd0a5631f27bbcf771e5a216c7c98c4119f636c40e6852b18f93e9e2238c909f2726f44dd8c12984b337c6388ccb039a36c46128cfa9f2f3e347cb8c7c9ef32b4c49f8e7293332c347b14c0b8566302c4cc8c8715662c0c1c68c33188e2b44569893f1e863d142958c71039a1d1c27e8f371bfe2c347b18e6c98172664569893f1a523c147398c231e863c5c27e86dd1ce934fe69f8d7c9eef34a43a38f051e2e308a4cccc87188e2b444788a851eae31344cc8f371e923ddc7c18f711e8636bc7c88e789eef266479b8ad3127e39cc7a18c87188e2b444788f4913662cec74b4f919e923d5c7c84f83817623545728bdd1f062f1a4cccad3127e205c4698dff1f293dfe59f8d4d1d2e2f1c0108ae49f37337c7cd89811efe26647bb8a35022a302a7bbc9991efe3ddc7bc8c229eef3ddc7cd8f7f1332321c2218f37015a2acc581838d1866311c5688cdf1eb604547b98ccb1cda07324cccf7f1f3626047948cdf150629fc4cc89c31de63d5c7988c7718463e4c7d38d3693333e6c4c0899913363d64611499b933626647bf8f9b13023ddc5d18bab19be34a473c8daf146a28dc51e8c4119f636c40e68ccb09fa37f45fb8f2d10a224ac6068d331e6a023457f4f59946a3e066208c7d1f2f33ec7cb852a9ecb178c1c68c331b6233ec7c68f2d10b639b25fbcb0d1302310467d897d17da285c5fb896d188e2b446e68bad1eca)))) (q (q (ReplayFast.packedGroup 6 0x26a47bf8b3d185a35347488ebf178e2e5c77a8c009faf332c7db8fc9085225dc74f8c269f3f2b244d68fd51f3e321c6238ad111e22a147ab8c4d1e1e2cec74b4f9f99963edc7e4845d12ee35ac6b28439175a37046e687db1f3d3f5666689ad19b2321c5598b03071a30cc6238ad10f8a2a0c53f8ba303ea03446418e6f0cee3eb463b8c1a9d3f2eb46e64c819fa2297c4ce8c87188e2b445428f57189a2fdc4cd8c8115923a7c7ea8fd71fbe33344d689d7190e311c568899d13363cdc5598b03071a3d5c6948a85174607d40688f9d039a14ac63e8c231cf23ec44d68ad10f8a2b2c64186730cee3f727d8cc6715c63ccc5e58ecb0c6a3ec27efc5b502c63a340058cd71712364a7eacc871eae311c5688a85189a26746408ac91d3e275c4cd89751fa2297c5c68ccd1e6e2acc581838d17ee34a47ea8c871eae311c5688a85189a26746408ac91d3e33344d689d71fa2297c79b8ab317ee337c6948ba303ea03447ce81cd0a56332c63e8fb7184610a4021845d1cf23f7c4d689d7190e311c568899d13363cdc3e28ab316060e347ab8d29150a29c45358acb1906309c33b8bad0fb633947b98bcb0c6a33846fe4fdf98ce2b8c7998bcb1b8218d47658439185a37f46b68af114f13f567ea8fb70852010c22e8d6b1aca2eb47b98dcd165a2c647ef8bad190e311c5688f57150a29c453587db1ae62f2c5c28de50c6a30b27efcacb14f236c40e6852b18fa308c73c8dfd0b6a04345b98d4f15c60b746334fb19f6237f27eecc2d18220c3c6724ce195e230b274fcccd135a23c47e68f0f15ca3a540798bc69903321c6238ad1133a266c7e88a5f199a3cdc5fb86f119023a7c6438c4715a226744cd8ccd1e6e23c45598b03071a2a147ab8c4d1a5226a47e68f7f15ca30b45e38673057235345658b3d1b623b446fe4e9f9fae3edc7e482b114b236a438a82851d1a002c66b8b891b25320679b8fd10de2321c6238ad1133a266c4ba8a5f15662c0c1c68bf71a522a146408f371fa21bc44ce8975199a321c6238ad111e22a147ab8c4d17ee26a47e68f7f15ca2f2c6168bc7153a2e046a68b251b9a2eb474f4c819faa3edc7e4845d056229646b58d651b5232045d682571ee637046fe87db19c13f6e01a8fd995b23a8a7ebcf37190e2acc581838d1866337c6948f171996308c0e68e791b622b2c0f183831bfa02dc6174ed1839a3b4473c4ce19cf22b2c6118db119c231f27eacc87188e2b444ce899b1fa2297c79b8ab316060e345fb8cdf1a5229c45358f171996308c0e68e791b6216d45658fd318a337f47b98bad1aca31446134fd3990e2acc5428a7114d62d6c595cd8f085211746b98d6b15b210e46e04d8f97be2e246c94e9f9aca31144164fd1990e2acc581838d18663f4473681cd0a563d147e54fcf95a22c546e68bad049a35945e5882d153a2e046224fd19fa2267479b8c8715662c0c1c68c33188e2b445fb899b1f9e3a7c7e58d8f190e311c568899d13363cdc5598b03071a30cc569893f1e8a14ac0e68db11596078c1c18dff016e30ba74fcfcb1e8a14ac6388163039a29747468db11f4a002c5658c2f07063cd26c7cfcf1b1e3a7c7e54d8f98e23d147e54c81933a3cdc6438c4715a22fdc5b98cf7190225245d68b051b9a290458c8d689fa3321c5598b03071a30cc7e58f450a560734736899d1fa2321c6238ad1199a3f2c7a28c7114ba2fdc0b18e8d00162d647db84290a5607346d88a6913723cdc5598b03071a30cc5388a6b14fe25d44cd8acb1b1e26746438c4715a23f2c7a2852b039a36c45598b03071a266c5658fd118e23cdc6198ad3127e23ac6178e9f03c602dc6ff4d8f95923e944eb89ad185e0e0c6138bad0fb637346c78b2b14b6265c6eb4e9f933a3d1429581cd1b62321c5598b03071a311c568899b159629745fb8ad302c63a344a48b051f6e10a479b893f150a29c45358c27175a1f6c7b98dc11bfe2dcc4ce897500d2117402184291e6e321c6238ad11eae2fdc5418aa915ca095c21c856d1b8a35b46e68a7916322bc474f499b92ea266a74fccff1ad20b6474f4fd1990e2acc581838d18663f2c7a2852b039a39b47e7cc87188e2a147ab8ad111e2313466689a9133a3f345728bc7167635327e6c975199a26a44dc88f10ada27746e68b2b164a375c07d8e909f970acc7a1499d9e6e3d5c6438a85188e34a44ce8f0518463f2c7d58f171f8233327e5cc871a523c146118c7d0a5607345598b03071a30cc7e58e6c9f67212c4538f689f832ef46438c4715a223c45428f57189a26a47bf8e95185a03cc1448bc69f97321c7e58ac91eae34a47828c2318fa14ac0e68db115662c0c1c68c33150a311c6268ad117ee33347d28a5f185e03447e089ad1f653f0678b8fb707ca2c442248383185a2b2c7e18fc10aae33ba588cb8919853f2e3788a671a523c146118bf7199a3f2c6668c871eae34a47828c2318fa14ac0e68c4715a223c45428c4d15a624fc4d48f7f185a2c446438c47150a3d5c66689a915a223c46268f7f185a1bc46948f0518462fdc569893f1f9a321c6238a851eae33344d48ad111e231347bf8c2d16ee2e247e24fcd9cea2cf46a68e911d7e2f1c5cb8ef515f53f2e78b8fb705623f2452c8da9178a1c54746800b19ae2e246a14fc98b6a058c6ca8fc797aa3a32588cb11057239d277ac2570872) (q (ReplayFast.packedGroup 6 0x3edc0b38c871f522b247ab8fd1150a311c6268f7715a2223c5ba896b1756336c5d68f99140e33624b5c16707ca26b46438f57150a311c6268f7715a21f144b58ae5140e275457a8f3317663d546334b11962230b2768cc331a5239b47688fae9f3326b46438c4715a21f145428f57189a2acc5e38dc107162e0467289a51d45350e6868c8715662c0c1c68c33133a39b40e64faf94be02247d78dfd05ee2f8467b4d218f623482622cd0d188a321c5598b03071a30cc2958e6d0399281e4d68c4715a21f145598b03071a2b946738bb50cee320c464854b1a4125ae0028c87188e2b443e28a851eae31345598bc71b820e2c5c08bfb17663442588cc771836274c4028af49f5334347e88c8715662c0c1c68c33188e2b444478a851eae31345fb8d2914c23ea47368cd9039a14ac63e8c231cf226747db8f0507ca059c21485b502c63a34329894906422c145888f57190e2acc581838d186639b40e6852b18fa308c73c8cd919f63f446238ad1111e2a14626896b140e33646198a6d14d62eac6a18e6f07e23e62503ca0718262f1c5d782571a4225ec56a4b11985a3ebc58880bb1fb22a745e54faf99b230cc04485a10fce37f47378acb16e60b746544d439a5222942668d431bf933be497886519dd267666f8ccb167626727d4cd0d190e2acc581838d186631142958e6d03993f665d682b701762b2c7ec8bca92d72eb405d8d4b179525ee3fc897b190531167a28fca9623281c66d8bc7125e2b92686cfd1190e311c5688d0d16263d8a6a5ca9d1fb72e047574d0d9812321c7e88fd5159234345338ab316060e346198c4715a20cb47ab8a85189a2fdc6948a8314fe3c146118c7d1e2e14ac0e68db11fb62e8c1df84e3185e320c6a58c2d1f422d0c5728c77178e306c43282a7169a35ec5d58b111f6e0f927edcc871eae34a47828c2318fa14ac0e68db118123c5c7e88fd5159234345338ab316060e345428c47189a2b445fb8fdb1eae321c6048d291e0a308c78b8fd11faa2b246868a67188e2fdc5428b751a46322c6228bad0baa2f2c54e8b811d4531166438fd11faa2b246868a6717ee30246948f0518463c5c5ba8d231312002c66b8d4118de0c840b185b5188a321c7ab8d291e0a308c63e852b039a36c467d8fd115662c0c1c68c33188e2b44447826b07f22a146268cf115a624fc28c83f1190630bc4b58acb15e239d44528a0718262f1c5d787d704ae3ea2622cb891b253f6e6168fa115ca2f2c5e38a9d1fb62eb42238acb15b2311475180fd19163ebc6bb4d4b94ce2dd4691800b1aaa3e227edcfd110ca321c6948f05184631f429581cd1b6233ec6238ad1111e2acc5818bf715a624fc5038b79011218cc5d78e751ce233dc16c81630b6a38941904e5b9cb611427d4cfa915a9350e5788aca92f71f5c738496b899a22146098ec7177e1f5c4b5897b174a396c6e54c099fa22a147ab8c87188e313456889a91e923f4c4ce80f3164e2f1c57285d516d134366438fd11faa2b245598b03071a311c5688bf715a624fc6868f6311aa266c58c8b25161a26747e58f451bfe14ac6388b73039a36c45658f9f14ca3022686cc871a1a308c63e852b039a36c47e88ab316060e346198c4715a21a1c5fb8ad3127e29b45378a611ce63d0c4b789ab10b62b345c588630e7a320c2ba8fd31e2e3edc0b38d9d00c6174c6174c099812348a7cfcfd1190e2acc581838d1866311c568888f150a3d5c6268a7114d62bc46168fa115ca2f2c5e38ad91ae62eac40f8a07077e30ba4cecfd1190e311c56888f113523d2474b4fd5990e311c56887c5150a3d5c6268a8314fe15447bb89ad13ae339457a838b18ee2f1c60d8ae5139a17546f24fd39fa2321c6238ad111e23d2474a4fa18baa27744978fa09d3f3a7c6264fa1969637927dfc9d70ada2d2c7df4fc3950a3d5c6438c47189a3e847e14c8194be16d421c8d951ad62f7c22e4a3792ea26b44788f0f1d2e3a5459280f31b9a28dc5e34fc185663d0a7e8cf37190e2acc581838d18662a147ab8c47189a337c6668fd1177a3eac7e08ccb039a39b47d98ac91f863a7c6164fd19e6e321c5598b03071a30cc5fb8cdf1fa2297c6408e6d039a16d47e98ccb02c63a340058cd71faa3f4452f8bf7190e2acc581838d1866320473681cd19be3f4c665899d02c63a340058cd71f6e0ac40ae8f9f19b2333479b8c4715a22a145418a7f0de23f2452c89771b522f1412b8d430c2a37047ed8acb162a37345d68ea31702352a7eacac91faa2e246c94e9f8512085c7b44fb39f6631327e9cf9f1eae321c5598b03071a30cc6408e6d039a14ac63e8c231cf2333479b8c4715a223c45428c4d1a5226a47bf8c2d08920ae473780b71bf93e7e7e8899d190e2acc581838d1866320473681cd19b2297c6668f37188e2b445fb8cdf150a3e7c7e8899d190e2acc581838d1866320473681cd0a5631f461185b51cf2336452f8f37188e2b445fb8cdf1a5229c453586f11fa63cdc7e886f1190e2acc581838d1866320473681cd14be26746238ad117ee337c58a8e9f1e6e3f44378899d1eae321c2da8a5f199a311c56888f1150a31345fb89a91efe30b47e789771b2a2f7c22e8d6b08722f1c59d8d4c9d3f332c7db8fc908ba25dc74f8d649fa72b2c7e98dfd161a3f5c6668c87188e2b444788a851eae31345fb8d27183a) (ReplayFast.packedGroup 6 0x3b4e2178ef09c5f16d452f82b916ee2e246a74c519b2a30944da89d712de28e27c0ca351f013ea66ca8c251a52308c7828f1f146a3654611899b1e5e39e43e288f1136a275c5428f291e4e31d45fb8d2914e229ac7b88fcd14be16d45de80e90f323ea45098c470ce63eb45958c509fa706ec3cc8aac9b6f2a147948f2718ea36546128d291b6e3f4c6664db795a23df46238c5718463cb47828ccd150a3ca47938c751efa308c73c8daf1f9634d63788a67159a28d44ba8f7d184639e42488d9517ee34a42da8d350b6a1bc45338acd1e523c9c6da8d95146a310467d8db1039a14ac4ba8bf71a4e36dc22d8b2b17163cba6dbc5b50de2299c4d48491183a2cec74b8e911a9a3afc5cb8ae118022aa421c82570ee22f0c6db8e2f0042301422e8dc5199236940978d6a9a6b37f45868d3508b638245d6856d0dc22f0c7978ad9153a3abc4a88b891b2534d659e8b0d135225d42488b471d22353407d8ae115522f0c2b689dd1ba62c6c4d14b8b8dc22c547044acd914e212c6524f819d8a3e027e9ca35150a3ca47938d951fa63dfc7cb8f2d1b1e315c60b8d2907f22b4c49f8acd0b6a1bc45338a351b2a2fdc5c48d93002631847c88d0d1fa207342958c7c959b234c73a4fd39b2a309451a8f471fa63d0c6118f971e5a26a451a88f10d0e36547948f27150a29fc4b78a39159a276c4318e95177a2e2c62b8f6f13e227bc4f58a851a6a307c7698c489a6b28d469a818b14220b046718af705a9305e4c08f809f071e1c5e74ed1914e212c7ae4fd18bc60e346198fd11b613e465368a6b1f21363e57c8f6e9eff365461289a9146a23c45fb8d29150a308c73c8f0512ea266c7978f7f146a3654611899b1e5e39e44788bf71e523c9c6948a851f9a297c2da8fa918ae1bc44698dfd1656363c453884b1b813dfe7968c47189a3dfc6168ed10ada3b2c6e68dfd1632046c5788b8916ee3e0a768cc47150a23c46268ae51ce22f1a7c1cf831ab12cae51a8a8514e229ac5ad81e316553ea65428c4d17962aa47388bc69f0730a42144f4795a624fc7398f4513023d1a7e9ce791b5e3f2a62ec49103761e6462e4f8b8bc60e346198cdf1cda336476b8f8a9dfb12444da8e971a9a06ec62e4e9983761e6464d4f918e9e35727b8cccd136a23c43e28e9502e233927d6cf29150629fc0fa80d11dce343433b8fad1de128e66668b470d0e23c456688630e6a28e2686c5e3071a30cc66f8c2f1dae30327e8ccfb188212bc76f4b8b94c233344d48b471b2a29b4537868711e22b345c588630e6a1cf47488ee716461a0c2ba8dd71b3a26947d14a0f989a0c2c2688a0e9ce326bc59d8d4c9b2b321c5428f57188e36547388f9f15923f445de8c09185a34345ee89ad15662c0c1c68c3315a21f146268d29150629fc73681cd0a5631f46118f051eb62b945e3838b18ee306c4e98805158d3d6e5a58f5a9f3f31340ab808b1ed126761138bc89a1b321c6238a851eae36547388fd11e523c9c63a8d0d15a2055c4ce8f949a1b2b247ea8ccc981331342d1853f1ed13f066d78fc0933b3e845e54e71990e2acc581838d186639c45ee899d1cda0732738ce7118123332738cfd11ce20efc3bc8ba31a1a321c5598b03071a30cc6238ad119be34a46658f17039a308c6d88c2f1cf23c147b1899b1ee62c645658dfd103e3e7c16e8801189e330a738ce7118123332738cd95177a3f446438c4715a2223c5598b03071a337c6948ccb1e2e07346118db11cf23c1467d8f6311aa266c58c8b0d19b62de45658dfd17562ebc14f8f9f1ce20d9416c8c4315fd34366868f71039a321c5598b03071a30cc7364d0d9fa2343442d8f431b5e3e447a24d0d9b2a2ef47e88c87188e2b444788a851eae3134569893f1a1a308c78b8e991ce63d0c4d98f7f1dfa30b45e586ab1fa5343673c8daf1f953f4e7e98ac89b2b36546664f919cf23e446384f1f9cf236bc7e04fd393ae321c7ab8fd1150a311c6268f7715a21f1447889b51fa63a5c6728b2714123c7a74cc88f11aa3a645bc4d95990e3d5c5428c47189a3f446ca8c2d19de34347c18a5f1f522e8c5598b03071a30cc568832d0f8a2fdc5368a8314de29fc7368cd9039a26747688c171eae321c5598b03071a30cc6868e6d039a14ac63e8c2317ee3f447c18c47150a36546168a5f133a3b4466c8c4d19de3ea45d18ad1111e34a47db8fc91e0a059c52c8fd91f12354c2518c82982f2b244d685b7190631dc04e8c1b13a620145a68ac71af62ed45988d9d182e348a6cacd0d1f06297c7d48ba31fa2321c5598b03071a30cc6238ad11eae2fdc6948a851cda33640e6852b133a31f45ba8c231a4639e40058c8b19ae30146aa8d9519b2297c5d18c331f12320c2108e6f06a63eea6cacac90b6e12346418e6f013a36546c98a5912ee0b747828dfd1fb22c346e64fbb978a369452c8fba9f073ea46868fd1190e2fdc7c18a5d1f6e059c5d18ab316060e346198a6d14de39b466c81cd0a563d147a1862711762b24641857518b13e0e6438ab316060e346198d0d1ee239b40e64f719fa2321c6238ad111e22a147ab8c4d19be34a42958ccb18fa3d246118f711f063c127b8cc87188e2b4466f8d290a56332c63e8f4518463d0c7b88f049f533f446438c4715a21f145428f57189a2a0c53f8fa915923ddc4d68b1117ee34346228a5f1a86))) (q (q (ReplayFast.packedGroup 6 0x3b9e6db8f4714c636545fb8a8501a20e547968ee7159219dc4eb89ad19ca30445de830f1eb2348a523cb7319d231b4654497f91aa25d44eb8b1517163dce6e788a1132233927b7cba3146a36dc7a38a6314d236547948f271a522a141ed8d0d07e210ec0688f8b18ae2b242da8ad115f23dbc7968c41184639e4782899b11aa3cbc7b98dfd19d225fc5858a4714a6294452d4ef993b63be24bfcd291e0a23547628db719d22524582800b1aaa322c3298b73146a29a46ca8bf7150a285c447899b1ec63cbc58c8d171ab229043b882d9175625fc6998c1316d61f5c56c8f9b1a423702595cf29150629fc2e08ef097d7298c67b82dd17d533fe5658db0933b2db44ce4a6f94da29bc5da86771f3602746ce4d0f9b26343c6d24f5996ea30b27bccdaf1ef239e44c08f591845309e5328d23198e055c6524991892a0d4464d4bef892a0e2c6724a71875611f46524f479b2a28d47a382b31e853f2e4c08f58964332c45e24b2396462c846eb4db79b2a36dc7c54f8188920a246404f8b946a3e2a6dbcd95184a3ca46948a8314fe36dc4e189e913da3bcc7988c771566311c7c68c230c862b4467d8e791e0a23c46d8899b039a3cbc2958f811b6e3bcc6ca8ab31e8e3f2c6ca8db71de63e3467d8db1039a14ac5598c4715a234a47988c231e0a266c79788f113da27a473c89e513be30946938c1d14e229ac66689a917de2eb44c88c271b2a34a41c181e31a1a02dc6fe4c27984e10a46148cff188e2b445de8b2b177a311c56886431b2a2fdc5388a6b0de207d40688ac91a1a03a45718c7b178619cc5e38c2708722f643408d6c965716d452f8c231cf22d1c5fb8d29165637f459e8b1b1bb133fe7bd8e971bfa2cd45ad8cff18012fbe4d4897511e22fdc6938c1d1a522a145388a6b1ee637346fe8b19164a078c75f8e9118022e5c67f877102be214c5ec8c270fb63c542da8bee9f0334dc7b18b19164a2c346fe8ccd17ee349c60e89a915b63afc5098c0116ee2bc408d8771085230a46b44bef887238926dbcd95184a3ca47938d29150a31d46db8bef1b6e36546128f8113ae1c742a88f709f033e046664bef892236d47be8f4b18463c1446a8a3517de2e8c1df8d0d199a25d46118e79150a3ca47938c751b2a34a45388a6b1966116c71d8e09165a2c6458a8b0d18163cbc6fe8bc315b2207c7728bdb1ae52fbe46a8a851e523c9c63a8f7d184639e47a58db509222fbc51a88d512ea36546948a7114d6116c7188e3b1c1216c45968b19162a2c345bc8cdb1e5e37f45d7829f175634cc16c8c0b15fe2f0c2d38ad917b235ca5f7cccd196725d44d48e971d2a2c9c59280f31966373c64d8c0b93ba37aa7c0c8f11b6e2a147948f2718ea36546128bf71a4e307469489a91f0226047b1899b15b62c645928b0d1d2e353475f8c0b09a2284c6118e791bfa28d45bb8c411e5e33ec578811b1b6210a40e68c290a5635a43b88c009f0336546db8a851e523c9c569893f1a523c147398c231b1e315c51a8f811746216c2718f431dce22dc7c4816717be2fba7c0cdb715a624fc73982b31e863e04569893f1ce6365451a8d291e0a308c1598f4307f2337c1f88d0d1fa23b5c7ac4f8194ce28d46948f051846223c37b88f11b2a2fdc7c0886302e23d644de89bb13822de460a8bbd1f723b9a7d1cd0f17893ee67dc85751f1229647d14f819b2a30944d48b3b1d2136de5428f291e4e31d46ca8a6d14de36dc5d18f8115a23df46238c231e5a39e46d78a35146e33345428f291e4e31d47c08ad1188e3cb47be8c231a523c146ca8c251a6a3e045428f291e4e31d47be8c231cf236bc7e54a3798ae1fdc0b48ee71e8622dc0868d9b02ce2f7c5fb8a5f1712364a78fce311ba13e066668d951b6e3e040b487f7184a26d44eb88f117462a147948f2718ea3c7c6118f971e5a28dc4c08fd31d2e3a5477d80f3155928de6ca8ad3127e29b45378e731e8628d477388b7021a366c0b38bdf17dd3c7e6ca8db71f021afc68687f7184a2e8c6948a851e0a3c7c51a8ee7116e28dc4cd8d95146a3cbc5368a6f021a0e0c6cd823118c23b9251bcf2d188e28dc6264bef97ee297c5c48d929f0333346db8a851e523c9c6ca8f8118463e5c6c78f2d18ae2a147948f2718ea2fbc6ca8981184623c46128fcd1ce22ab27c0cd951cf236bc7c08f7f1f952fbe5d18d2915a624fc7398bef1e8636546128b3b1f5228d46ca8c2311e226a47488c7d0a5607346d88cfb18823afc57d8e97177a028c0988b6f17123f14717874f1d9e34343638cf89f53234c73a4bef9b2a2e8c5fb823301ea343451a8ee7021a28d45428a6d14de152c6cd86bd10b22f946f88c2b07222fbc6fc88a71ad6367c1c18a789b6f2a147948f2718ea36546128d291b6e3ea45088ccc9f533df46118f05199a25d45428f291e4e31d462e8db5136a275c7d48efd024a0b1422d8e6519ca2bd41c58e19193627342b68e0a9dfb25d462e8491136a3bf474a8b2501e63744570856d15522f0a77dc56d12ea2c9c5928efb1ba13ea662e89b5168e38c47198efd1d2a339459187ff1c6d28466db8d95184a34a45428a11146a36547d48c171b2a2a147948f2718ea3ea47cb8d95146a30944da87c51e8e31447a18fad13ae2b4c49f8d291ee22ef40dd80e90f32284c71788d31ce928467968c471f2e31346118a371e09) (ReplayFast.packedGroup 6 0x350c5e88aed1eaa327c77e8fcb15660f6c60685311d9231cc7aa8b1111a637ea764cceb1676234c6e88dfb08da076c6e781db08da2c6c58989b916762cb429883db11e2297c20d8ec91f9e38c42368531083628d45858c4d1a162f1c3c3815f05ee214c68a8df91cae3b945de81731ca630b45c38b7718b138c666d8fbb0cb63b946184dcf81a23f24583cb071f75336e5d183f118ae275c6768cda98b318e46884cb79f5e31cc6bb8bf3183a39dc5198a311a862f445768ab314be106c6398f55193e3bf47e58cb714be3d5408a88d31bf61a746748cb518da002c1908cd71c3a3eec3f983db18b132de6758b3b11a637ec23681db0d3a37441ed8c0d196e3eec32d80131dca2c147e48e69191132de06883f1072a32dc5844dd1962626e44b98b1b041e23546e88dd51b9e38c47e28fcd1d2d3f3e6248c889aef31cc5718bf31839281e3c28a0692f72e34068874f1a9d3ebe1598f589aa7304c6a94bf997f239da799c9dd13fa0e92503cbcf1dca345c3588e5315ae39f27ccc9db1bad2bfe4d48afe92d723dc67c4bbf937626fc5d5881f177e2b2a6d6cc0118393e1e4eb89ad1f0d312e70684f89e57275c35f8f2a94a32dfc73e4ee393ae19dc1d28ee319c926464178e39132214dc6724e3793ba38da622cbd115d9295666a8c2e9aa732247648f0a98f3275c2a88af5085e3862698c9d70aa2339265bcad11912304c7648c4918ea315c57089d718ba1fdc33b8d15196e33925b1c55115e93b265408c309f771cac6c94d9b8202366a68fc1011a3d3f260a2874f179d3f3618584d11935350e6398c14956733c45598c4119f636c450a8bff199a31cc5f98c1d1cee2b8c5e98bd115da350c1598d071f9a269c58d8fcb1c5e26e4623869d03b611b452f87c5191a016c55483b9162633c45598c4119f636c41ed8c0d1616342c636878710a633ac66b8e251676364c4648b2d17460fc45848ae5159227747e48f869f9b234c6fd4d4399e22acc6208cfb1b6228545ff8bd317a22bb46398ccd1f96350c1598d07162233ac4d48bf3183a2b8c58d89751c5e26e434e8a5f03b611b413583b9162633346788ab318822cec5968c8d1f9a263c7dd8bbd07b630347648b6316b634c40078c7914b2354c71783f917460fc477b89d71591354e6c9801317be2c146858ca31e7a354a63cca5b0bb231e2764cb131c5e0f6c5de8b1b13722cec596869d03b611b40988ec916ee2dbc5758ce312ce2ecc63c8a5914aa0fc46224ec98d3a076c2368d171d921e1c52a8cd714a13eee71788f11a2a3a4c5e380fb1f76312a7e6ce2f11e239c47e68dac9a87234c6fd4b0b96262eac58585d90dc2003c5ed4c459f46364a63cca5b17562c2c5ed8c4694a30fc46c94a5594aa294463c4b118d3a297c0ed83b918da33a465a800b0642335c70e8d930fe60f6c62ccc0d122a0e5453a4fbb93ba375a57bcb6f15ed331e5b98cc69aa72eac2ec8c91169e3daa63ccc8d1c5e311c5648fd9189a312c5508aab154e3efc7b58b771a2e31e417b4fd99c5e23c45e38f0f1a293bbe4f48eee9f9306ec7878bc295ef17f468b4c8d8c86311a778c2a71de126ae4d58ca50f8a189c7b28af517f627544e9838b1919338e59b8ce29da327bc4f58ed099c721bc67c4fad92922c1469e8d6916be2f9a609c9c319b53afe1ad8c131d7d35be5178d6e98db11b46748c6d179d314660b8981146a310260bcc7d18463b0a732ca3314622f445764efd9eaa28d46204a1181f63412772c9271dc938be5688c469f8b277c4f28b2e9f53313c6b04f7f950232846d94aad848e364466b8b7300162f227e9cbc3004233225f3c5fd17cd34d66368d169d5b2c7c7564a37820208bc7114ee99dd22b8a7dccbf915c530565e98ee91ced3f465ad81e31ab1337e0b98ae095ff2cd475f4be78602351a6d4cbe71b51336e644853b1cd229ec69b4bdb95a209ac3218c631922329c5a78c7b155630b2772c2a51c452cb64ef89e51bb13dc60b98bc695c739dc5744d219d22304e3328e9297a3257c5e84a5b83b61a746858b071b213d666398d0717a62fcc60e8e769a0f257c6834f5597f23b627e5c5e3071a30cc66c8e6d19f628d46208ed9183a31cc5f94f4798e62fca766cecd127e260473a4f3d80862b5c5ad8afd1d453ca67948a8314fe3cf2591c7c511e233347878ce5054205c45918e9295a7170479c4ee794b2368a6dbc9db1d4d3dbe4ee83dd074936566ca8f6f1f153f0615b8dcc9edf3dbc7798ab31b2a311c5688d291e62308c782899b1e5e39e47e088d31bf93f066db8fc097ef0c946494fc19ede3cc46118e791f8136de6db8d9517ee3b9c1ed8d0c9edf36547b78ad3127e34a47a38fcb11a639d27b9cf29150629fc7694f47984634a47b78e7911a637f27b7cf6f1b6e3d1c5318bf70b6a33a40058cd71712364a4bfc2dd1616333a773c2dd148d3dbe6ca8f8b1ede2e8c7a38a851e523c9c63a8d95150629fc4eb83db1a1a0e546668f9b135a19dc7738c231f2e3df43e28ed318213b9e7a38d9507b634346668f6f072a3e6c33b89ad0876275c5d18a351b6e2fdc6948ec51cf23c144ba8ee711aa25fc7978a471bfa2c347048f729dcf3d1c6ca83db1a1a33347b783951f3619dc4d680d113ae2edc5d18a35150a3cb46238ad10f8a266c7738c1119ca3cbc0058bb3061e313c7aa85051859)) (q (ReplayFast.packedGroup 6 0x306c55ec9db15792c465338fa517c2299c6ca8b91150a2c446c98ccd08223f7c7464fa59b2a2e440d585b51b253f7e0ab808b15692c465338d951722196c58881631d192c46542815701163c527d8ca851f62297c5888b891fbe308c5428f3118ea3df43e2813114fe2a0c7d28f971da626c46ca8b91199a3e2c67189d718ae2bec686899d0d7e002c6088d5514dd2c465c48a5f16060e346198d29150a30946388f57190e31f46238c23182a39e466588d307b607346fe8c2f16223f0c79b8c2d16ee3a7c2da897a9f633c9c5648ef3190e30946c78c2314c62e247ef4f9d87b634327d2cb8916060e346198d9517222a147ab8c87188e31f429581cd1f8639b45888c2d1f4a3cdc6048c2f08923edc1f28cc29fbf34a473c88d31bfa2dcc6ff81ab17c22fa26ffcd95172216d46c94a3f985228fa62bcb891b2a2e4462b85b51b25315e5c48a6d150629ac53f8013035631847218be102c633546618c5719b92bbe5c48d95172229b45418a6b14fe2bbc667801318c2390c66a844f1b19315e2f88d8c9faf2a0c53f8fd71416343264fcb811c5131666ca8c591a513db65428c4d1b2a2e446568bcb13ce2f1c7ba82571b493dd640a8c05186e14547ba8cd2995b2e0454e8f1294232a0c53f82a71e7136a64d8855113ae3ddc57a4ad3950629fc5694c8184ae320421c8a591b5235aa681cd010eba04ac5a38d0314223a4a51aca35138632b478d8f6d193d3c8651a8c9e9de33bc467e4ed39da633f2618cc3119f93cbe51a8f2e987b28d42f18c3d1e42399a56eca3515b934de69b8cfc9e4f315c7934db59b6a3c9a68dcd1b1bfd2ad651a8ab49b7f28d46df4dc3946a370a6e0ca351b8138a651a8e289bf328d46fc4e739a3639ca699ca351a653bd651a8cac9ceb346c73a4c7598ea3c9a620ca3518812c0e51a8b029faf2cac1e38ac89f8b28d4581838d186639b262cc20f1d8538c67938c751f2a315c6048c2c9ddf3e7c0ab808b1ddd3cfe6948f3f1bf92c4651a8b03071a30cc6668fd51cd93b264eb8ac69aef27a44f68a129f8728d4581838d186633347e18e6c9943365469480811d852c1e6ca8d29113e3b0a77cc94d1df12efe1138e8e957b2d3415383391d4d2c264d38ce29d833b046884ee397062a6c7894e258e6215646694cdb8d423f02609c1831a4539fe2278b831cfd3ebe32b8efe9aa70ce458b844716aa3242528cded14a13e9e58b800f1f4d322605b8c2e9f4f2d3c3f38fa69ba3155c7a3c38b158d30366958a8f1a21331e0c68db698f3298c123869d1b2538ce24b8b771a213b6e0a48f7a991f1a742b48fba9dff274c5a68efe9f0f1fdc7c34fcf934e0a9c6714edf96ea18346914f1d94ba3c7276bcbd31dc2307473b4f459e8a3d0a64fccad188e14ea65cce67150231da624c9c31e523f2c5034c1f99fa32645038a7f183d3c9e67e8f27140e312464c4d1b927e346c65c4cfd99fa33ec6d88c9f1eab3b5c7aa4ec19cfa12d2785c9c31e153b865f98c391995325e7338fcb0a7610bc5644fcb981e399c735ca7b18ed36ce5b78aea947f28fc5e74efd966e2baa732c6771a61305e4ca813113ae3b4c558cdd7038633e265bc9dd13f23aca66fc4911fa633245548cde9e3330145e24b35966a3c626c3cc631b0d2ace38b8ca497e32fc46cf4a07999a281c4d48ab3196e178c1c68c33156231044c08c390a56305c1598d0718fa308c7328efd18e633f46d98e6b155e3f2c64b8b8912ce0f6c4698c2f1dc211b452f8ed51b9e3b7c7604c9783b6234c7704a07956632dc2f1838d18662ac46208981187214ac60b82b31a0e3bf46658a630f12045463e8c231cca106c6398aaf17120f6c4698c2f1dc211b45b98a07192d3b064f88db51d823f3c647897313e2154438e8edb05c60de47198c789d7f2cd475f4ab3999a32dc67d8db118e63d5450a8bff1a862f445768fcb15660acc6838b8912ce331c67588d317f20f6c6068f471676076c67d8db1142a2ffc5e88aed08da26a420d8c9f12e62abc5548a5f00b63b546e88dcf1912354c7d783f91f9e304c5d18cdb179627742b683a49f5f364c32d8ee51cd1354e7e78d5313522aa42488ad11f5e2f0c62b856d1c4a2e8c1ca8ee3161138966c9865b1c4a232458487f71dc53d1e5718f4718393b5602d8a5f08362abc1f882571b26196c4a881ab1dca38946158ed5157a2a6c3cf8da6998f2e2420d8cb71eaa2abc5318789022a0f6c4698c0d17f211b45b98cc7140f2ab4005865312920c8452c8cd7160a31b45038d929ba7110c0688d929e3f26a45a38973163627742b68f1f1ba603ec4d14db9960a36e25fccbf91bf534fe4ce8b6d1a7d3dfe1ee8eea9f5f2b447e78d5318ba315a628cad71a2d32de66689a71f96178c1c68c33187214ac65b8db119f631441598d07146a310463e8c23146628c45e88aed13023bf44b98b8912ce234c7868faf03b611b452f83b913e226ec6d88cfb19fa36cc76f8db51d823dfc7358dcf1f9e2efc6658b071f76196c7728ca09f5f0f6c6174a7794ee2422583cba307e20e546478c830e3a3b8a5dfca5f08da076c6e78163192e32d4636800b0642245466b8e1d14ea0e547dd4edf83b636c461983f904d63b7c5df8ba3160e342a69ac163192e2dcc69a4cb7996e333278fcf1f1d2132de4d38cb71f5e297c6398d7717e6307473b8a331462) (ReplayFast.packedGroup 6 0x2b227dbc08110863eda651cd95142e2fb4239820f1f6f39cc7a04d2794aa349c581838d18660acc7a2852b039a0f6c6174f8b960a3e2a694cd951a5239e47828daf1f6d3e2e3b88f8a9ceb36546948e751a363ede3508f4299df2a146238f57189a38bc1968a8314fe2d0c6778d7b18ee2d3460d4f8b97122f3a693cbdd1a523054581838d186636545c88d27183a2a145368a6b1f1639b47ab8c87039a38bc623852b02623d1463e8c231cf23c14350859907423cdc6fe8ccb1f561d3c5b98ce914ba3edc4a483e5160a328c5d98a0b1aae3cb64758ac89947269c6718c010ee22e246514a5596060e345428a5517463cb47ab8c871c5e311c3e28c4d199a2b9406883f1072a3cdc5648f771faa3364641867714162fea572cae516060e3461983db1cdd2b965418a7f1e5a2b944ed8c7718352b967968a8314fe2b94581838d1866331c7968a55190e3f5c56486f11e6e2a147ab8c471a52305471783f91e622e8c581838d18660f6c6178c67039a14ac6658c7d184639e46508fdf1bfa30b45b98d4118de2bc4565894d1dee3c12663c3db1cdd2b9663b8c1a9faf33345428f2d1eae321c6238c4d1c5e1f1452a8ba316060e345418a7f176e26b47eb8ae51e5a2a0c53f89d318ee306a572cc1115ea344c33b8f77178e31dc79b8ae5183607d44fc8c8318ce331c66c4f2d9a523cb45a08a551e622cc45a18b371de63e3467d8db1039a14ac63e8c231cf237f46938c1d180238bc3e28c591592311c6468c2514c636545c88ccd1f1626744a48b051f3a0344542839519da3e6c6168f8714e63122779cc59184a298c5418ef316563434068843b1ee630c2779cef318b230945318d951722349c60e8d29150a363c6128f7d13622e8c3e28f9d072a3e6c6668f4d1f153df65428ef318ea349c60e8d29092236d47be8cc91882308c67d8e791b6237f40e6852b1802298c6ca8b91133a25245828ced1f39363e7938e3115f2363c6168d231882308c4a48cfb1cf22c146d88dfd039a14ac6008f9d19db36545c8843b0bb21dc45e74f2d94aa3cc462c8c2514c626545d18a831e5a2e747ce4f2d9a1a03441ca843b1f3633347c589a71e5a269c6ca8b911a5229b45418a6b14fe38bc6468f8d15921f1467d86771f0e275c6d88bbd182233b40e68bb30a5631dc63e8d37184629cc73c8ca11f513cb67798c311ee63cb44d3899515062b440988cf9038639a44b38963183e276c6db8b291bad3cb6793867713ae30442cd88a10106340467c81c31c32259c4b18f979d663bc65948d049ee73bcc6ca8b911a522a145368a8314d629fc5d98f731e4e363c6118ef11cf232847188c2d1f532dd46fe8d230bb23ea40054c5987e23e72798ca551e6231647cb8f2d07e23e72796ca551e6231647cb89af174636546948f2d14aa3cc462c8f9701a23e72796cf2d1e522b24761898d150a311c6268e2f1f16275c5914f97990e3cdc78786f115913cc652a8b03071a30cc5428c231e622cec4d78c751efa04c44788f97190e3c3c63e8ac90a561bc41f881cd199a3cdc6178f4915a63b327cbca851e6231d47be87c5135e3e5c6c78f9d01a20fc41ca8f2d1e4e3e6c6668f8b0e3a3992766ce93014633e252acd2914aa3b345778fb114aa2e247ce8d29173a3b145338d9517223e2c2da8d930cb6004c5f28c611f123e446618f9b1756207c48a8edd1e5d3b166118ec518b23c146208caf1bfe3e2c0098c611f22330c7968b0b188d32be6ca8d291e0a263c4c58b9d14ce2e446578ccf12fe3cb45d585d9188e259c5ed4ecd91a63b346208cfb1b6207342958f3e9dbb36545428a831e623e5c63a8c311efa199422384e3111e3b7466087d71a652bbe52a8fb1171236545c88d29150a2bbc7938ac91de6363c6118e7918b22c1c6fe8f2d1f3a3e443a783e517be37fc52f8cce9bff29346ff4caf9b2a2e447c8874f195e28fc1f24aef94aa3e7452f8fb114aa26bc59d8b47171234a45368a8314d629fc577897719fa308c73c8b071bfe37f40098e4318c2330c66a85d91b1933f67c58ccd150a2a0c53f8f311f2e31d47be8c1719f929567d88c8714aa2b24787cc871eae2a146238c4d1e1e26d471787c511e204c459d8e93141633e47ec8ae513aa2b1c4618ccc94172a0c53f8a0a9fb326d471788f11e1e3a4c3e28bc71fb228247648bdc94ab321c6238f571f622a1452a8f6919e630b252acfb1171229547ab8c87188e2a147e289e717962a744d78b3b132a299c7178131168e2a0c53f8ccd1f4a30ac5e28bb306a633e40e18c7718362c444e889631bad2c4653f8a8318ee306c581838d18662c441ed89db1cdd29565428f57190e311c7d88cf318593f165428f57190e311c6268bc715ca3f145d98a5513f627e45884a55935e321c71788f116763a4c0988cf901463332588cc871c5e2a0c53f89671d4e31dc60d4fc594ce3e9412b8c2b1b4933ce6438e2f02622cec4d78a1119f223c45418a7f199a028c63b8e93183600840b98cf29f633ec45338b8916060e346198d951722349c60e8d29150a3f145c48b109f8b30946388f57190e38bc6238c7d026230546118ccb1cf207347e28fdf185a33344d38dff00262c146308a5511a6338c6fe8c010ee22f3c2ec83db185d3da662687170d563da252acb03071a30cc5368a6b17662b4c52a4fdf990e38bc5418a7f18ee))))) (q (q (q (ReplayFast.packedGroup 6 0x295479b813115a236d42488e991e722b841ed8f2114720e346198f531cce38e47938d73159a398c7e982b9188e236c27283cb19a62afc3308c2f180a350c7718a19149e3692731c13115a23ce479b8e9909222f0c6da895f12ba2cec4d789951a021d74731812b168e3a4c59a87f11d6237245898e0f13fe340a6eaca0713863c8e51c8f23188d3b8e37889e4957f23ac55f4e3982623cdc74c849115a23ce45e18e3918ba3b8c6ee4f5392be257459d89af026236d47318f5304fe083c6e44d7394aa04c45688db51e6e3ce45708f21071a30cc61c852b18fa308c73c8e9909222f0c1ed895f12ba26bc7318d01159a35cc6238ee313fa3f4c1e589891b922c4c4b88dd50742227c5fc8dfd19a231cc6838a59185e03442218f809dc727644af895d167626540988db51a0535ce71c8ddc99a329540988ad11b6a3c841c68c331722187c6688bf918e630bc22488eb1eea29845e24f399e7231d274ccaa915562b8463a4f37940e2cec4d78d010eba04c46da8ad1092220bc4f389ed190e35340798d1507b63cdc6688fcd1d320e347938f3918ea2f0c6648a39188e399c1e58d73140e04c42488d010eba321c4f68ad113ce3ce463a8cc9105e36d459d8d151d323c9c5e18c4707963f3451c8e6717023cdc1c68bbd07b62ddc15c8d11180e3b8a79cca81188d35ce52a8c33187214ac63e8c231cf22ef45c88bf91bfa31cc61788eb1dc62b9c53082b109f60e847928b8917be3eec6834cd192be2574680875d026236d47318cd1113e3722771ca5514c22a746198bc511d61bc46178d4313c928be4dd89c108ed39a651a8ba593d627bc7ae4f0b953a055c5328bc4937b26f44dd8cc09e873d0c5408ead1e16270c6168ecf1e412e7e3708b1519213ab65038a8114f6306c56e8af914713aee52e8a8107ce37e454e81571b4527961598d069dd7249c1528e549a0726a45cc8d029dab14c476a4f7f93d227ac7bf4d3f94ba089c69f4dcf8ad21a746e74d3594ba13f469a4c6398c627ac7754d13935a2edc689496d92da336a75fc9a91d7d3ae64f28eb892f325e475d4eb193ca3ac275bc9e51d6d3a964f28ea49d6b25e475a4a2d945a3ab2513ca27173d26fe4df89e317492b267a18ac91cd1311e7a18c471cd137de564853a9473311c29d4d4f971a353a78fcb131e3d3dd61448f74995b1aac65649b3936628e268ec5191a3938ce5c18e3298db13f46364be796de2f9a52dc41b14b52ab65318aac948f13f45234beb848e2faa5f7c9ad17dd336e58a8cda9827298c6094fc1962a3f0277dc9dd1df53d6e3f58f5a966b26a459a4eef9dde190a4ceca5d13392e2e4ba8b8a9a971aac6a54abf94aa176438b8aaf157e293c54d82571b4a13ec40a8df7186e28ba55fca5516ee176438b8aaf14322afc65f8a611dc528be2728cd2957f1c5c0ec81911b4e2afc6694a198e2e236c2728da7180e334a6b4cf751b4935b652a828905722ddc40b8439146228cc554878704ea200430085150cc235ac6b68a7916b63f445c28d691432344416c82f5145e35cc5448b7d1c5a071a515ca2b145a351a735cef51cd62b7253eca0714fa2a0479c4f1b9dea14ec78d8bcb188d3cde2488db518d133c67d78eff034e3c227a1cc99140f29545034f79929230dc6884c87967e05cc68a4e859d0a37d26e2c7f90b9637125f6cb3f1d253e6658e8f9894ab29545f68c871ef20acc7a14bed94aa2fb467889a7199933c652a8cf11e6e328c6948c231e2e349c67d8f57150a311c6268da9159229946ca8b911f3e285c73a8cf712922c0c1c68c3307b631f429581cd185e38bc6664bed9ef20acc7a14a179b2a285c7db8bec9c5f3d5c7178131188e36545c88a8519c62bec7c58bab0bb233bc6164da99c5e1f146d44f9f9c5e1f146238a85177a3e7c56489d70aa23d9a678cf5719f638bc3e28c471a4e29545428cf1177a3ecc7bb8ac91e8a275c4d88f2c99e333c467d8e2f1a4e2c0c1c68a8314fe310463e852b039a36c4787838315963be463b8c1a9e1f3d5c6208c7d19f638bc0988c47150a33344d38ce315f63c3c5b68b7118e233cc6164f0f988233c47878f17199a269c67d8e2f0262338c57d8227188231f429581cd1b6233c467d8e2f0f8a349c581838d1b2a2e444d38f0f1e2e3a2c0058f351746248c4758f4e9e5b05a457a4f0f9e1e3cb47ab8c47150a3c3c6798ac9185a29841a98f6c988329546118e791b5e0acc7a14cf187b62954581838d186630bc0e6852b05663d1267dc3db14aa2c0c1c68c3319f629546788db1039a14ac1598f4499f730bc0e6852b05663d12678ccf114aa2a1467d8c411eae3f545728c7d1eee3cdc6518c711422282c7184fd599e233ec6208a551faa35246788cfb18823d5c5d98c4714aa2a145368a6b1aae33c467d8c411eae2ecc6238d9517222a145368a6b16e628445058c2d159217645328d230016313c5c48d609aaf31c45088a0b185a2b245bb85d919463cdc4758d571eda030c3aa8a4f1856395c6d38cd31a222afc64f4d4985663d127eacf571766311c52a8d95150a285c5f68a11141630b45648fd51b2a2e445428a6d14d623ac2248d571e6a1d5428a86290cc235ac66984f5087238a46a48b8116e234427eacf371f6e39d27bbcf57188e2a147d58fb318e23c3c5644ae59eae311c52a8a85184634a45058f371f66) (q (ReplayFast.packedGroup 6 0x3aca503cb4d06723aca64fcad1193d32e665c8a069f973f2c5034c97992e281a76bca551dad3b8652a8ee09a8729546a14f5994aa3d62792ca551e49303e6078a069c5b29547164ac594aa2b12733ce67140d30e652a8c389b7b29546de4cbf94aa32fa729ca551ca52a1e52a8a869837306c5034b5794aa2d5a697ca551a5d37ce52a8df298e729546394ceb94aa33aa7cbc9a31b520e342ec811b1a593cc65038a5509222b446ea8f391d323cc4664838b1346275c6d4838d186628e47cb8fc7140e12445688dd51e723a647988cc9132a0e2c4d189d7147236d45de8217158e399c45080830aa2264467c81c318760ce475e89731de13f1e7e389950716268c4eb8ad11baa36d42a88bef132222840418cf903863f7c61d4fc79cce3f1c4ca89a31142020c6808cf903863f7c61d4fc798222b1c5d181690fee1afc62e8fc71a82297443a8edf0016252466b8b05191e3d646a48c2e9f8f2b446ea8f3918ba0ae44d18da9071a30cc6778c2f140a3f1c6508d269f2f281c2488ad11baa3ce474c8f3119920e2c4d189d714723e5c60885511cce085c5038a5515a228e44d189d71baa3a641c58f97182215447338f39158e317435f816909223cc46648da9071a30cc6378a0715a228e44d189d71baa3a641c58f97182215447338ac71e72317435f8169174612447988cc914aa2b446d4838d186630e42958c7d184639e44698b8917f237f45708c4718e6332c6838c2f14ba060c6ae83830306290a6aec449054a35747dd4c6f99de30bc2248a0519423b5c7584d4194aa268c6d4838d186633ac6938fc7185d3f7e4b989671a0a2ca475e4ca197022dd46888f77000a322c6094f97932a268c45080831a0233e40e18c3b12e6259c7cb4f318716268c4eb8557158e228461d8b4d12ce3aca7ebcdfd13c9331e65a87f318d92dae5f98f6d983a31524d1ca551b520e3461989a31cda31ca4d1c9a311a62fe24d1c9a31eda2dac3958ad11b520e34619869d08da33a419083db1cde3b946234bfb828a3b925b5ca551b520e3461989e51cda350a538cad11baa29c479c4a2d945a2daa64fc559188d355e56886cb188d268e52a89a319d636a41c68c331cd929ae44a8e7c9b5b36b46fd4a3d940e2b4451c8dd51e722ef47a58c5d1cce3c9c47582571b49383e7078cbd119a3ad26e2cdc519a62b5464a8a3d08722b5c5c28d171b312ace5688dd515663ce2572c6f108863eea4d1cae513453f5652a8da9071a30cc60e8bf31faa30bc6394af785f22bdc5af8be6934736a41c68c3307b639ba572ca5517ba26a479b8b471eda2c6c6d4838d18662b446ea8a3915ca25944b18e6d18e6350c5f98c1d16762c2467c8c551416028c0e18e9118760494162845b1d6a268c4e88e0e94db085c7ed4d4988da3f22505ca070742083c7888d071cce11b452f8dce942332b46524ae594aa36a41c68c3315ca39b46a14ae594aa2b446208f2714c23db41dc8da9071a30cc7368c731712234c4f28bf907e211b40ed8fbb0cb63b946234fd58b8230ea7b6cda9071a30cc7368cee9e9f02244328b4d1af53cd61538c3a9963297412b8f1d1962368a679ca551e4a194c6744c71900a30ea787ce3d1d5531062178c3a94ff29546d4838d186630e42958c7d184639e46fe8eb09507311c7a2c4e519493dde52a8da9071a30cc61c852b18fa308c73c8daf14623d9e5198f419e822bb27b0c27f1ec133be52a8a1517fe350c6224ce3820630ea7dbca55146628c47164ab38d562aca717c46d1a6935fe1538a7c92b729545198a3112b632ac5538aa305f20c041b58d7e96072c4c1078f629ceb2a045644a179f4e2b2a735cf9f1cd53c8e7918a069f3f281c57c8f229877281c5688ae11472306a4f8ca5513e2270c63e8e6b187536564698ae69b532b446da8f20950b39dc5e98dfb0e92341a7abc7470f123a327e3ca5501a21d3c2b48a4519d636c46418f47021a35aa522c5690e9e0b740688a42987730ec2954d5d92a2004c6f68c6116f63572521ca631e8e35ac5218a451f8e364a7a3c5150d02359666b8cfa98eb190c6ea8c7499f7295479285310836365c5268fba940b29545de8bb315562aa42ac844f0c72311c79d8c4d178e281424a879919f63bb46b28b751826394c0054d6594aa311c56e838d15a21f1455589d7136233ac6088db117461fdc6418443021a35ac72985149ddb3bb45034cfb8ab218e46238add071a30cc56887c51766349c2ac8639188e2aa45558f3b189a2f1c56887c513ae2ecc67d86390ab2311c2278bb315562e8c0b485511aca27d45548ad10f8a2be45d98ef518d22f1c63b8e6b0d9615644ed8ca31e86155c66689ad1e8d35961c68d6499f7344c6664add95f234a456e4f3b9e76281a6b2cc4715a231dc5038a551a0e306c7338ef9182a31cc6d88acb0fb61d1c5c08d6508ba1a046458eaf149e3b7a693ca5513ae26c460881691dae341a57cc64313d627bc57c8aab155e3d72694c64318ee3bd457c8aab155e39a2651cf271bee2be477a4d9d8c9a059c5138d9c93ef27b44fb8f8195a2329479c4cd1940e275c4ed8df71835340e7618eb1946628c46224e39953638e250ccad10796311a6d6cdad1ced398e5308da29ae72c9c4fc8e929c73125c7198c071b453d4e10b8b8116ee0ae46064ae195a229ec6234f3782622b446ea8ccd140e) (ReplayFast.packedGroup 6 0x3cc265bcc4107b632dc4fb89ad1e6212445688dd51e72155c6648a391fbe399c6598b31177a36a41c68c3315a22cdc5a08a05185e31cc6758bf91c063d4c6234a0597022ef46d4838d186630e44d18a05089234440028c291c063bc46658aeb17f217f40a28817179d380e0028c8b0e8e29746914cb795a237544d18db51c2230ec6208339196d3c1e22486731e0d3f7e5688dd51b6a3f7c24a83511c213f7e4d1895d12be36d47ef88d5131238327efc9a312e6268c4eb8ad11baa3f7c61d84911e722f0c4d68e031e622c9c19c8eb29c07268c2a889d71876380c4e783a49fbf268c4eb8e0b16a230ea62eca631a452aee6888abb1ae932ce6598c5d1fbe372c4af89a312ba36d47048e3b18ba2b446ea8f391fbe3d2c6e589a31b6a302c7ef827f013231745688dd51e723d2c2c88b7912ba372c7008fdf1346138c62d8c5d1c0630ec4ed897306721a92605ce1118162d4461d4e099c1a25d41078b131c1132ce5688dd51e723f7c7a58dcb12be25746da8f611966383262ecfdf1b96257c4d1895d1b6a23544c48e0c9fbf257c5688dd51e723f7c5688dd51e7231744be4fdf9e4e3f7c4698da7162628645688a391cce3c7c4d189751b9628446e58ad11472399c6d38f7f14323c7c6d4838d186630e42958c7d184639e47078b7716e229fc6fe83db0566341c6178b8914ce1bc4221841b15ca3d1c32d80131ad632047108c37148213d46698ee51909383e6d88e051626286478f89a312ea36a41c68c33187214ac63e8c231cf2344400284b51c1e38245c883a11eea341c5c58dfc942331cc6a18bf9102e2ddc7a28a11096a341c70783a11c113f7e66f8fde9c1f2b446ea8f39134612445d6856d1a962f0a5c5cc291f6e205c2368b89179d3dfe33984491efe268c6d4838d113e02dc5c58f069eff112415c8da9071a30cc5fc8c7307b630ba702ce051c0e36a41c68ad11baa3ce44d18491170a2e045658bc3001e2c5c7bf4f7594322acc5688dd51e72299c3788cad188e329446d8f751b49369e4ae895f1b9636d44c48e0c9fbf268c7ef89db18753f7e7ef849115a2375479c8cc91b9636d46d3875d1cbe383c0924da79c222d2c6e589a318760ce41538eb29b4b36945278da69c1f2cfc6e58b4715a237544ca8c3b054e2d344b28e0e9fbf12445688dd51e72332459f8dcb1352268c4ae8db51fbe321c74b87f11c2238344ee8b4b131e382a4bec97d0a6e38ec4d189d71b9626a45a38b1b12e634144d48f37167631044b58e9292fb268c4eb89a912fa0e2c6208ac692fb259c6e58db515a237547088c411346275c6e58c3b16a23aca6e5c45b15a2375479c8dcb1e4e31744d4897d0fe22cec749497d95a2372c7938dd512fa268c79c8c5d08b625cc58d895d12be36d46e38987135238dc59d8e929e3f2b446ea8f390512085c6524f4595a23d146234dcb9b9628644be895f134625746da89951e3e1fc44c38dc712e638da78fcb3b1e3e25f422d89a91d223f7c7498b911b520e346198c390a5631541ed8c1d17e630046398b71147a30ba6e5cad11baa25f44af845b13522d1c79c895d1b6a12446648cdf1fbe2cfc6438b350fe23a646e58bc3163625e45a58965165d36b66d4838d186630e42958b7716e236b251ecad11472375479c8f4b1cce11244758a61195a32947ba8a3c9c6f26a45a38ad11baa268c6da80f301f638dc6f14a1185722b446ea8f3914ce1bc477d8a109fbf2b446ea8f390922332466f8bec9e3f25f427c845b1d7e2bfc15988d3131234224bec45b15a225f478f8aff188e227c5688dd51e72337c62e8f27143228e47a58e67177a3cdc6d4838d186630e42958c7d184639e45848b891fbe2e4444f83a1143236a41c68c33187214ac63e8c231cf2262c46d8f111bfa3f544f2844907e2299c6b44fdf994a2a7453083e71cc60ac440a8bdf186e3d1453f8dfd15ca279278fcad11baa3ce44be8cdf18ba3d2c5dd854308b626a459d8f1f15a2375479c8cdf18ba3c9c50c8a391e96399c5de889f07423f7c1d08b911b520e346198c390a56262c7888c1d1802247c6dc4fdf994a2e0454e8fdf05722ddc688866114c230146d183e7188d3f7e50c8da9071a30cc61c852b18fa308c73c83db17f23c446fe8c73183a341c6178c0114ce1bc42248b7119593c7e6a68d1916763c7c4d14f4585722b446ea8f391ea63d14669498b943236a41c68c33157e3bec7ac83db185d3bee15c8a1915a2299c3788f751b4a236c623497d92fa116c5a38ad11baa3ce44d18491166a3bec4c7898b1676345474c8bc3132a3f7c5a88c3a97b32f646ac4fdf98163ae471f4db9851210e41d0889f172236a41c68c33187214ac63e8c231cf203dc6dc8c1d17e631cc7ef8da9071a30cc15c87711b063ddc1ed8c2f193e35245ec8cd29fbf0f6c6fe8c2f1a0e11240688f471ad536e65c88e771e222f4c15c87711a0e36e47584d839b723edc792845d02be360c6b582c7179d360e3058d829b73106c6dc8d0a97b330a40024efb93522b446ea8f391346124474b8e951df603cc74c8bc299672b446ea89a31b6a23541078cb29adf196c0098cab160a2bda78ecb751e3937be6f78bd91add37464d68dd09f8f276c7e34ef19b520e346198ed71d61280e6bd8a0318bd2b6656c87db1d5d26466d4838d186630e42958b7316da36b27e3cb4d031a))) (q (q (ReplayFast.packedGroup 6 0x2acc6ea8f39150600146458e8f1476309a541ccc916ea2b447ef8f271b520e346198dd51e722a0c74c8ca515c2311c46d8f971e6a234c5688fdf1e4e332450c85d91dd629fa7cbc3db185d3d166398bf912e613f46138949186e2a0c74c8f4517563e5c2ec811b194a2f0c7338ae113ba175464a8b8318360f6c6338acb074a29dc6a94e999d323cd2785cad11fbe3c9c79a8c0519922acc50c8dd51e723694785825719493cd65688fdf1e4e33245598dd51e72002c3308f3514ca2dd47478a3b184d3cd64698cc9196636a41c68c331872332c6758bf916ee2a0c2ec83db185d3a665688fdf1e4e29946648a9d156628646028da307ce311a570cad1199213946234a8395a23f7c7938cc9156628646ea8f391a22334c5c08a82999312445688dd51e7233245688a391baa2b8460d89a309223ce474c8bc31e6a27745a48a0702552d2679a8b43132a12445688dd51e723a645e18b4b134627745a4895f161225944b38cc51d4a376a74ccf3513463a644ed8c3a93231bc46474ea98fb62dfa7a7cc051d413a6674c89a3140e30ea627ca671b9d3a665688dd51d3232cc6d4838d186630e451c812b0d0a313c7338f4f1d5226446658bf916de2c245754ea995a2375474c86851472313c733886502560f6c7ef8f271b520e346198c390a5631f46118e79132a269c5a18b0919f230ec6238b93171225944b38b4d1d523aac5018cbd1d6a2eac31987e7177238fc4dc8ae3183a2fcc6008c731b6230bc69c8acb1aae3654216803d16b6359c1f38e2710a5264658489909e9f2d147a78c3a989f313c6d98ad11baa350c79c8fdf1e4e2b3465988d31dc60acc6774db398e632cc6758b7311a62fe2627c12b196636a41c68c331872313c4698b091322332c6d98bf8989f0f6c6d4838d186630bc5688fdf1e4e355c6ea8f39159a1a140958a9d1d3232cc6d4838d186630e44ca8b43161230ec6238b8912ca259c5a68ea91d56280c75a8bab1c7e26e4627800b17aa332c7744bd595a2375479c8747184d313e4758c05189e398c54b8d5a9fbf2b446ea8f39134612444eb8fdf11422f5474c8c7115a237545ea8e9907163f7c450812b135a268c4eb8cb31b520e346198a3913ee31046898ac70aa21afc7338b53185e234c5848a0496a72b4451c89a31baa2f5474c89d71fbe22846208d130aa2399c1c589ad158e2ef40b48ba313ee32cc4698cee98e333246388dd097ab3f7c45089ad1346275c5688dd514723ce44ae849117862f541ee8b531bce18d46388e049bcf33246f38ad11baa3ce46528fdf025632cc5fe8ce31fbe22844d689a313ae36a41c68c331b6230bc7098ba31246320c33b8c411821384e6d4838d1b623f7c45089ad1346275c7098da9071a30cc6718c2f193e112478f8bd5174e2b446ea8f39194a318c5688dd51e72329440884491e3e12d472b8df1105a29e46d04c6399a613946234e1399061fdc33b8c4118212ff66398ceb16ea32ec4a48c4111a62c243a38bf915d60ae47c54de79cce154467383510cee38146f38bfd187638541bc89cf18b63b1a671c49115a2375479c8bc317aa2d4c4d183dd13ae338c4428c3b1d5233147098585162e318a5eac49115a2375479c8bc3194a3f7c45089ad1346275c51c895d17aa2ef41a889f913fa18d47338cc918822ed435f8c110cee30ec0c68ebd1212114462d8ec6976b268c4d68fdf1142275c5da8c110fee05a45d18da9071a3c1c0958cb31866234c5848dad19de36c46178acb1906327c5c288111a22198472b8e4d1aaa20b46b58747144e3bc469387b1013a347a5eac49115a2375479c8bc318823812677cc7319de33ac6a18bf91a0e298c6098bd5191d2ed66d4838d1e0e3f7c0958cb315a22ed433b8c4709ca37ac33080051c9a35546458de9186636c46178c831022248c4018a27174137a66758b7519d6350c60989e49bd732cc6d4838d1866334c64f8c67185e234c5848acb19d626445c28c0c9c0b2d247ef88a1135a268c4eb8af5158e30ec58e8b511c0a37ac6f48ebd0c9e0a8471e4e05963a275c4d68af51c0a0d243d78f0e9fbf31045688a391fbe399c6e589ad1baa3ce42488cb719923acc5e18f31164e2c941ed88d314e2381c4af89a312ba36d40078d870dc226247064a719b520e347838b8116ea29c45688e03181a311a759ceb316a230ea759c9a313ae30ec19c8eb2996f32dc4d689a313ae2b446ea8db51c222b444d68dd51e7212447058cb71cbd382e5e18b431e61384657a8dd1187638445a88eb30f5e2d2c7054e5f9696279c0418e5f1a02166c70b8b43161232f46bd85bb1d35372e65b8fdf135a268c4eb8ad11baa3ce42488b1b12e6372c6648c711f8e2d0c7988bc316922d2c6828e0b07ba38140418e5d1cbe234c65e8d7b0b763612702c9ad13ae0a845634fc789222b446ea8f391b96332463889a31f8e30ea6e5ccb319d636a41c68c3315a2375479c8dcb188238140028ad114723f7c7338cb31b520e346198ceb1872332c4d68f3107b630bc2248b4117162fe26e5cca51b962b446598da9071a30cc6758c39199628e47ef8e67000a0f6c617844911a62e2c5fc4dcb9b962b4451c8fdf1cce3c7c2248c9f19a613946234dcb87b630ba702c9f715a232cc6758db11c0a28e47ef8e671e3e36a41c68c3307b630bc2248c9f1a2127de4d68b311882) (ReplayFast.packedGroup 6 0x32e46fc4f819f0227264e482b318ea26746bb89f118463cec4e48c75133a35dc4f88c231cf228cc4e48c75192626746bb8b43151e2b8c60e8bf318e637545a08b2d16be3bbc53289c31cd60e346198c390a562ffc67b869d001625246028d3d160a33345618af7152a1b1c6174a3396862a3c6ca4f3b9a0e3c145a18a8e958737544e48b41165a2d7c7778a6507e22b0c365879f1e75324e4e48c7513e2308c4ce8d771cf2324c50a8a33138639ac1c68c3313c237544e48b41165a2d7c7778a151466270c735838d186629141ed8c2e93c33f2c4f08dd513922d045968b5f1dde2ffc5328cf712922c145b98db118ea26746bb89c31cd60e346198c3b04d60b746548a171cd927864f08c2e9927324c5a28a8f1b2927864e48c75133a35dc5a189c318760cb44f089df0d8e168462f4b2d9682270c735838d18662cb46248ae913da27a45c48b2d189227b45a08ae914c63d046228cf70016252466b8b05191e11b45e787f3196927a650a8c4507b629146174c4591a6272463a899d1aee27c46118e79188a2b9a4f6cb41139231d44f689e907563d72574c2b3139231d44ce8d7713e2308c6838b43151e3c127a0c74716813d7623e8f5c946728cc1598a3113e2308c73c8daf1e812cb64e48c75133a29cc4e48c75133a35dc4e18c3b065a27844ef8b43014a32f2622cb43151d2ffe27e8b40942b28545ff8d4318892a3e58d89c3151e30ea5a0c965139231d44ce8d771686270c735838d18662d047708c1d1cee2c6c61d8b2d13722ba2561cbc51b4a2a6c1f38f3a96832d1c4e48c75133a35dc59f89c318762c6c4b28b2c951f26e45898b2c9327264c74b4f5996ee046c688499d92ca26724c9c9931d2539565818cca94773a3c51d8d22933b26744f88c231cf236544f88e55183a267458d8f59151e308c73c89c31cd60e346198c390a5630ec4dc8b2d16822cdc6fe8c010a922b0c4e18e6b071a30cc74e8ef107b630ba561cac319ba2792561cac31d3a36c44e489c31cd60e3461d826b13c6277c005865312920c845768efd186e2eac64a8a190e6238a479d8a9f1d5e3a045d6807315e539564ce8b1b138630ec73b8c551bf626e45a08b2c9eb3270c61d8f591cee31546fd89b916822cb2561cb1b138630ec5988b75165a3d644dc8c5497ef1d246834efd9dfa3a746d889c31cd60e344e48c7513da27a45b08b8517022e0c5658bc31e762f1c398806b17ee2eac66980051c5635146c08ac3143e39525fbc9c31cd60e346198bf7185e061c7754af395e62b2a5e8cb850a0a344277ec99d11a6324a745ce7717a63ac2649c9f1184639e46fe8eb0977f29745df4aed96e225246458c3715d92fde4e18c3b04d6278c4ef8bf6933b3a746d889c31cd60e346198c3b04d6278c4ef899d1756176408d8c2f15960c94649499d96ee270c735838d186630e429589f1184630ec4ce8bd31e0a39dc4dc8c1d1eb2265454784fd165a2cdc60087710a923a2c4a48b0517122f3a4cec9c3133a3d645718e9d1b6239ac1c68efd1d3a270c735838d18662f447364efd95963bf40ed82b31a0d3d664e18e6b071a30cc60e8f591dc13bf674e8b771dfa270c735838d18662d6c55b83db185d2a4e5498a911c452ade5c282f71cae057c4e48ef11a2235d455d8df9156e2ae45358def08463cea778c6390ab23cea77eceb108da3bf24ceceb108da13f46748949160a3bf65c48bce98bb091c62e4f59932a270c61d8b4716762cb2576c9c91a22334c5c080f71b812f464e18c3b04d6278c4ef800f0dc236aa652c4e50512334a74ece9d19d62c6c4e18c3b168e2cec5964e9d9d3a2a3c6398c151636329450a8bff17a22bb45f98c1d138630ec62a89b9165a3d6427e869d14c6348c4a48d3d160a2bdc77e4f5985663d627d6c5fd044e3eb44ce4a8f939231d44f689e90b4614fc7ae4e9d98e62fcc60e8e771bf62c6c4e18c3b18aa26e45a08b2c994b270c61d8b3116ea2cb45a38cea96bf270c5648df714f6306a6a3ca6516e62e3c5708d2312922c1469e8ccd15a204c45848aeb060217f41138d4716be2e2468b4e4594ca2dcc69189491c8a33345688131196a11b46528bb316122bac1808d3f1f162b041518a8f1d3932965328b731a460ee40b1800b1c92301462383e7124e368c525853c9d3b04bc74e4ae1999a2fe460a8ad1065a2ef45708ccd134e2b4409886431dde3e545518b4314fa0a9c7e78cf915d611b45c98d3e95c3375479c8f9516863c8c15982a7169a341c6bd869d175631b279aca6516e6348c4a48b051a7a002c6028653199a2b440988af715d62c245d98cb11d76311a4fecad111e226a459e889f1b9a27f474b4ab3961e02ec04089711b9928665b880f7192938ce71985d902362dfa664ca3314622d5a540ca811cd63aa66948c469d472a7c0e38ea31d5239ea7efc5590c722b746234a9595a204c460e8b091801321654a8c8495ff2b444788afe95a32b446ea8f391fbe3c9c6648a1915663cd46028ae1194a2a7477889a315a23f7c7938cb31b520e346198ed714ce2792778cda307ce311a570cad11fbe3c9c5708ef111b6311a778ccb313463bc46758f3515a23f7c7938cc9143236a41c68c33188e3bac1ed8c2e9347234c5688fdf1e4e33245598a191baa36a41c68a391e72268c2488b751e162e8c7a28cc916ea2b447ef8f2714ca)) (q (ReplayFast.packedGroup 6 0x38ac5538cc8966f34ac6ba8bbd176636047708b63166d34767b58a7d1a3a2cda5efcf7117d934765558aaf157a3e025b1caa3154235d469580931cea275c5b14b3795020e346198bf31cda31ca6c0c9a715562abc7c088f102622cec74980a319f12d8e5558aaf1f021f145518aa1177634ac6ba8bbd0c1a3e545d98cb916c639d27e0caab155e3e0462a820f12e23f02553caa7154617f46c04fbd955e2aac2ab863519092ea65518aa505b213d45d44a2393b23a9a510cb4d14f928a65578aab17992d5e5ab8a291ab12d5e66b8b571442288c6c84edf95462a8476f860d1f7a252278cc0051852198440b8cc91fa711b45e74f7195562abc7b58f711fa53e8e2368bcf10a63a164ad8a7594ea3a1453a8a5f171a2a041c68c33187214ac63e8c231cf2333456888f10262307454a8ba517e630047708b8912ce2ecc4d3833d0c4a31cc5a38aff1d7e2cd47368b9119722ef40688fbb00262c146a48d95131e38544d289d71f4639d2742cae31cee297c540838d186630e46668ad11d0a2f4c4b88a5f15020e3461983b9199a2b441fc813111a62c246fd8bb3067a2e244b3846d03b63c640ed846d199a2b44098896717122c2419e8bb3166e269c4dc8a5f171a2a041c68c3311e22bfc75f8b35131e32e46e78e6f18ce38544d289fb13ae2e1c68e4f1999d636c47368c2f1b9e32e446a8f19134a29641d28a791b222e8c2a88c8317be367473a4f1995020e346668ad107f23c644ed8a7c9e330e9453c85511a393a165758c73199639b458188d307b632e46fd8c2f08da373a6cec1010aea367268ece751a3a320a53aca81071a30cc61c852b18fa308c73c8ccd15a223c453a8c1d152a2e945f98c011dc2234c5d989e518e62bfc75f8b351d0a37f47368b9119722ef44d289d71a9239d43c38a6111d63c62742ca81071a30cc61c852b18fa308c6668ad111e204c460e8a9517e6300477089670c4a269c4f282b3067a31cc5a38aff1d7e2cd47828e6d131e385253ace7717a627926facc7d184639e44698fd6953f2aac54f8e52979b21944978c849c3b387466b83b9179a3b946fa8a75155e394c74086b101da33ec7118e849beb33340808a371c461f946fa8d9d072a2d625d2cc390a56307454a8bf3067a2e9269accf3199a2b4444783b919d2002c66b8cb512922c146858c790fe62e8c5d58b8d12be25745d78989171e2e6461e8bd719e633a44a48b051a163b3c2ec8cb50772002c66b8c790fe630f434e8ccd15a2223c52e84fd1b2229645d18bab08da34d45c68c371c82393c645832113122dcc5c78b99177a3cf46e2898113d627bc7c98f391b12232421f8be31c6a2edc5e04dc5977a058c77a83b91b892f5e5eb89bd1daa312c6c44dc59cd631dc734818709ca2a4c6e24ed597ae263c6604d9f987a2ef44978f3d1339345e6d88c3315963c047368b4f173d32165e38bc29c47333418385551c452e1e52f8eb10d3a11b45c8897315a20fe45de89671d4229e44d289db170e2b441fc8ea1177a297c34e88f1190a2aa45558d17057232747914d1794be1a7456883f91a161e1c66b8c8f15ca2e8c1d289d71bee306c53d8ac8990b2f0c7918bcb15422a8c5578e75178e2b94643801318f630dc5bb82b91a552e1e7338cb9181e2e1c5448a8d147237dc5e58aa9193a2ddc7d183f1190a2ddc5468a891bda3abc5288e33106a345a642c15f079e13ec3c884b51a162bdc6d18c9500a2321268bc0051852345a7d1cfa31f7529e653c83a49d43275c3fb83a4993b2b444788c4d185a321c5e34b87977a2b444788e671972303c51c8c4d17962aa454f8b87178e321c3cc8c2d1bee2ddc24b8c9d1d023b044818ea102362bf26b9ceb1131e083c5c88b1b12e62b445a389a907f223c44fa89e713ba375c07d8d731bca2ef401081bb1b0630f47338cb9071a367c19c8c0f147231346fb8bc714be3ac423682571daa28e46168d2d023638e26cfc9dd1e6629e628586a49b07297c34e846d1b062b9437889510026335c6f88b050a2a342c15c81e31ed629e421c8d9e9b073c9c73a8c4d185a2f1c15c805b0872360a6f1c97315a2378c62a8b130ada37326f1cae315fe2c6c5688b471352257c76c88f116062c4c4cd8b3b1d2e35346f18c9b1bbe378475c821b1bb234645a689c49a3334646bc87f7139a3d32536cc3d1d9e29b44ce4c65987214aa78dcaa9155e2f2a7a6cad10f8a3d325d2cc2f18e53ce65d28f389cd339a479c4c999392326478d83f9145d32662f18c99092231946344f6993923da27e9cfd31e7138c64e48e309da33b4479c49ab9e7227244d54fcd93923f32507c9c9141d3dae7b58f389d3f272474f4a7394e63ce2604c9c91811362e4e48faa9ebf3d7c79c4f659eca3ce27cacf951e713ece4e48fb2979727245e54c7b98f63ce25e1cbc31e7137764e48ddc9cc3272473049c59392271270cc9c91c3127ce4e489f29bc327246f04c4d939231324bcc9c912f13ad64e48eb49bbf27246ef4de39392378a64dc9c91935284e5098f38985b27246164cff99fe33aa4ccc08113313d0e5b68bbe96d315b45a58b6897e33d5c21c874717e13d3e7a78da29d9f3ce47678f4318ee3bd25fbce7717a62fdc6fd4e15999a2b441fc8973163625746eb83a50d4a070c2858cf918b60d1c70a812d1b1526764e48f1a9e7327243218f3898eb) (ReplayFast.packedGroup 6 0x30cc61c852b18fa308c73c8fd305663db468388d31bf93db67b68aab17762a847ca8e75177a3b7c65c8fd315020e3461988d3166e2fe47368c729543234c7b68a6315562dd47e98a81071a30cc5518aa117f227f46398d23129230dc64a8d2b089e0f6c6174edf9eda2aac5ba82b31fa62a041c68c33187214ac63e8c231cf2234c6fe8bf913fa341c6398a631dbe11241ed8c2e95572aac5578f6b11a63f4c5fc8c7315020e346198e6d15562abc5528f8093fb0acc7e98a81071a30cc61c852b18fa308c73c8dfd1a0e04547b6cb8905663f4c540838d186630e42958c7d184639e46668f6d1cda27f465c88d31bfa341c1ed8a5f185e03442218eb11f76256c53a4f6d961a3db24fec9fd199a3f4c540838d186630e42958c7d184639547af8f0c93fb2a041c68c331fa630e466588d317f1256e4ad865a961b3f4c5558aaf1f0223c46398ceb17f2227c59e89a9161a35344b889fd190939567e98a81071a30cc61c8aab155e3e044cc8e5517f13d7e5558aaf1f0223c47af8eda9edb31cc5f98f6c9ee3166462a4fd397123f4c73b8bd315020e345558aaf1f023dc458c8b5b15c634746838d751fa639dc5e98d1d1a0e3dc4571897116b62aac5578bdf1ed60f6c540838d1f02176415c8c671972336c5654d759aea001478c8c291972313c4b689a7199925b64b68f0919fd34767e98f7116b62aac5578bdf1ed60f6c540838d186634745558aaf17be3dac69f8e750bb20d4c6bf4d1d98ce30bc5658d1d1f8232e415c8aa69a3b3f4c0ed8e7717a63ac469f8e751a3a2aac5578bdf1ed62ddc5518aa119d63e545f489491a8e30dc5d98c949e1325c45558aaf1f0223c4581820f1ebe2f746e68e95017603cc6424f7195562abc5ef8f6b1fa639dc5e98eb107b62a041c68c331ee2176408d82b918ce30bc65c8acb1f8238bc6754f7195562abc5ef8f6b16ee3f4c73b8bd31d6235d40028c2908da359a6bacaab155e2f7c7b58b771a7e39d45518aa11aea024c6954d1d95562abc5ef8f6b16ee3f4c73b8bd31d6234fc73a83db15020e346198aa3154231cc61785d9028a0d4c6ba800518523474540838d186630e47e98aab155e2f7c7b583db18e630bc2ec8e7717a63ac40a28aa315422ddc69f8e7506a635d40028c29189e332c6d88b5b15963c647e08cb89a3b11b46b34bdf9a3a2f7a627ce7717a63ac427e8c4e97bf2d0c5dd83db15020e346198aab155e3e04478813117be30bc7b88fd307b62a041c68c331e122eac5a18bdf185e31cc73b8bd31d622aac5578f8102622dcc27e8fad15d62c245ee8abd14f93dc66758f71135e33e45f680a319992a9655e8a7c97bf2f7c7e98e7717a63ac40a28f0917562aac5578f8109fa313c5a18a7d169a2af45528cd897bf2eec540838d18662aac5578f8111e204c466689a714fa33e455e80a31cda2f7c6754aa59fa613f469f8e7514ca3c245d58e7717a63ac45558aaf1f020cb45408aa3154a0bdc4298be1188633dc5de8cbd0b7634e447f87371ac53c265558aaf1f020cb47848cb9145228845a18d7a989f11b45e74f099fa639dc5e98eb114fa3c2469f8e751fa639dc5e9846d189e0acc6834f09969a3c245dd83db15020e346198aab155e3e041968c67185e31cc50a8acf07b62a041c68c33185e28547848ba90d5a30a45b14acf9a722b3c5a68aab155e3e042e78bc7178627644b38ea6959f2b3c62f8f7116622ce46758aeb09fa3eb2784c3db15020e345558aaf1f021d3c78482ef18ce2d3c69c8fbd0b9e29f45e381a714462f0a7decaab155e3e041968b4318bd34fe5558aaf1f022a041c68d3f1ed63ef46788aab155e34fc7b58a0d1fa63e047d18bdd1eb62aac5578f810f8a37444e98a7c9eb72f1c5e18f5b15c533c665c8cf114f93e8e5558aaf1f0229f419c8efe9f7b2aac5578d3f1ed63ef45068fd31cee2f4c7c087c51e723e8c65c89ab1f463f4c73b8bd31d622aac5578d3f176e342c17b885317c239646358c5d1d0926ae68389ab136e2f7262ecb7318b93e8e7e98e7717a63ac440b82b31a0e1a746368fa2936f26dc4eb8f2c9a7f3f4c73b8bd31a7e3674540838d18662aac5578f651b022cdc7364d9d99722794553c8171fa639dc5e98eb116ee1a747d18a631dbd34fe1ed8a81071a30cc2ec82b9185e32e46c0caab155e3d9450a8c73141a3e040988aa3166e2f745848d8115d633ac18085fd09fa34fa506c3db15562abc7c0826b15020e3453e88051ed628345d585d902360ae46338cb91596354c5534a0d95562abc53e88051ed62ddc5d98fd315462a846ba8005096a30a45068b639fa639dc5e98d0b0566341a553c3db15020e3461985d91cdd35fe5bb8fd315462a846ba8005096a30a46858a0c9fa73f4c6664b379362275c5558aaf1f021f142a88b3715e934761538a7c9fa70f6c540838d186630745f98c73185e30e42958aaf15562a8c5508b891fa634746bf830119e535fe68e83db15020e346198bf318e630bc7708aa315562abc4d38b931f0204c459d8cf91afe3dac2ec8aa116de2ecc6ba895b03213f4e54a8bb31afe3dac5bb85d91aea0014540838d186630e42958c0115562abc7c088f11fa63b8475f8f1919713f4e61484fd1fa63eda59bc42f14f934765558aaf1a3a2dbc4d383db15020e346198bf318e630bc5518aa10bb22cdc5b78661000a)))) (q (q (ReplayFast.packedGroup 6 0x3a4c5de8e911722348438a872b1a86297c5ca8b0911a62ecc5c4896312ce0f6c5fc8f551a1e2e8c378851907e230f4633838d190630cc7378f3318a93d5673a8f9518e60f6c4b38f55190a279c5008b97161a285459d89a91d2234847498d43168e2e346fb8ef517e60e3460e8c3315c6282c4c78a1b1cde29ec5258e149cc30be45754a4b93b6306a500ce751f2a2aac5408b0d190a28546398b3b0e562c6c5a38a5f1eaa28045248a4b132e398466689a91d7e2bfc59a863117222ef458489e711a62e244b18bb317f236446eb8013035627ec61b8c2b1b463c9c6fb8bcb1e36399c64e8b7705722aba4dacaab168e26d47814e61999a31cc5758b0d190a285459d8a0114923d547308b910e56297c5b5889f17f21a746b78d909cc339d44d48b3b1d2e39847484a01990a28046668aff17222c346398a15199a32145008f110d3a2854666846d1f2a2a045c98b0d190a28546398b01140227fc73389f90e56297c7aa8c2114f6306c4f38fcf1e4e30b415c8bcf0f0e39244b08a970a79308658089ff1cce2c3450a8c8518e628044fc8a1a9e232bfc7888bf31839286e6428f5513ce2b2250ecf191a21279e73a8b3503761e644f34b939f2a39d476f8b0d190a28546398b01140227fc7338f551dea0e346198b951a862d1c52f8b93124e287450d89af11a633e44b1896707b62fe45d988171b9e319c6668aff166a30847338ccd14be373c5ca865b12a2004c5828bcf03c631445408f951bda2e3465f8e6f16fe39f44d28e15131e2e945714c21991e2e8c0fa8e6f1e66320c62acba5170e263c62a4c5196ca31424fccf950e561bc44fc8b93143626bc4698cf917f22ecc40b8ccd1cea297c59a87e5177a343a4fcce7515023e54378872b14be333459a8bbd13f2196c0d58c21185614f41f38cbf15362f145d98b0893f3323c4698bf893ff333450a89ff124e31da4ffce751f2a28046428b35177a2bfc5c88b0d142a27fc6fb872b16122ecc5c48ee707ce31da773ca5f0a7a308432d81d91dce36426ccca811b3127fe73a8a81199a2cd40dd87991b33366451c49e79f2a2c2421789c51bbd28066668c73160232147aa8a0115563e544d48b1b12be2d1c07980a301f62dac58989711bae33e44e589e713fe376475c8ddc93cf272c4e28dde940331cc5f98c1d18aa39d476f8c7317e6307464289a91d222e447498bbd15d62c3450a872b1a862d1c52f8f55162625c444f898f1e221a746b78d93174628045558edf19721a7452f872b1ade364c5d18b6f177a2c6c5a389f513ce06ec01089f91b0637644b383db187a2c7c7998d87071a2f9c66c8c33159632ac73788531951280650087991a9e282c1f88df69a9f353c1c68c3307b6319c7378967170e0e9464189db03ea3f2a6a7ca811dea3c8461e8bcb155237dc64e86f116ee0ae46a74e199c3218dc6a849d195563e544e889cd156128067ca8aab1636377c6f089791bb2280467c89c5038627446eb4a01939a2712730caab01f626a458d8b4716d625c46eb8b1301e627ec6f089791bb227447304b019cea2aac6398b1b190a2d1c7aa8ccd13523afc59d8d2101e603ec5b58b1312e22c0c1078b011bae373474b8a011f9a3784741897913a23762690ce751a4132165868a1518e633ac6668c851712393c7ca8a811dbe2cdc08a8e550016335c52f872b1b2225dc52c8949160a34f464586531ebe1bc45d18b8f16e632d457b8d0b1c5e2b845d78aeb17562fcc5688f3d1c8a2c2460e8bcb12ce2ecc62a8f3319623b5463a4ad18d3a1cac6668b7315a204c45328d230016194c4a48cd7180a392c69e8b0518f236441f88a5908da31fc7178af716b62bac5bf8b0917660f6c79a8cb11cfa3aec7378add1869393e4698bf8990b3e5459b8ceb199a29a45868a150e5631cc4af895d14be2e346428ba31312045472a800b0ca625241908c8b19ae393c7208c371c8e31cc5868115142a39544a48d3d001639447248be102c632143958a5f06020dac5b68d7d1b762b045b38a49019614f458c896096cf28546398b0d022a39540058cd70e56297c5c48d909c8f2bac4698b0917122fe45d98d9118da331c5b98cb508da31fc7178a5917562ebc7238bbd16b62d9c2368f3d1c3a32545518ac11e29387670e85cb18ea2f347b54e479c8e159438f8be29c8f391c4938bd71dd92ab634e8aac9c3f387c7728a371d112c6654b88711d1132165868a1518e63d7e52f81151caa002c66b8b891f75395667488d317f12c366a182b31a0d256e7338b4f950230b451c4ca79972329c6488b4f142529d64c08ec29f0320147354a35946a39aa5edcb1717b53d5e52e8f569b3330646264ea395162a345448fdb1d4601cc6cc4c199e362f1a4f9c9f31b8d3ee64dc8fb8945f3b7c5174dbf9e4628e46df8f2314722eac33982b9183231cc4698bf89a8b1cc46a24aaf9702085c6884dbf955e36fa552c97306721a92557c661194a0f6c6978c2f0a5630cc1c68ef51cd231f44c08f531846234c7864dbf98e62a043308ca511a636fc7a98bf89833306419c8aaf07b630ba60ccc191cda2abe6298b17197230cc629838d16aa3bd44dd8c909a570cb455549fd8f8a2aaa59bc88f155532e61358aaa9dbf0fe45554e7591e22aaa7cac13115552a866fe89e495572b446664f6d96ea14fc6914fd39cd239aa540ca81071a) (q (ReplayFast.packedGroup 6 0x11b420d81db0a62297c7728dcf10a63e9a4b4c46d0836076c2988a5f1dca373c32d8853187a3eec68583f10bb237dc5a787eb12d1364e5898f6297b72d3c1438bda9b2f365c5268d929f4f3a2c73b8bd318660e3457182b31a0e14c461e8ed91dea26646fd846d179e207c2ec8c531f4e2d3a6f1cb4d14d1319e4eb8ccd18ce2e5c2ea8d9894e7154453989d715e93ed67da83db1a553ed67da8e7711a637ea7dacfb51bc603446604de39f6a205c7458d490f0e335c0af8cfb198339dc5e989e49b3704346cd4fb59d1605145fc8ae3162625c461c8fb91cee2f4c76c8fb5171a39dc5e989e49f6b341c52f81db1f6a076c52f8e8b028a11b41dc8ccd15c639bc61e8e67071a33045718e6f1cee2f4c1ca83f1190637dc6f18d731f0e263c5c34cc19f76196c7728c769f6b332c7da88d519823bd41c68ca71db23a2c5718971199a269c7da8cc11dea0e3452f839507e2320c52d8ed91d162b8c4b88ccd134e3ed46608ef5071a0e5464183f1174623540ed8a5f028a11b41dc8989149229645758ccd1e9a3b7c4fe89d312be25744b983390aa20e945178bef0baa23544f94f4d9e9a3ebc7c38ea118362ddc2ec8bb3177a2e6c5c18ec095d73c9c57583f11e4e3eac6a182a713cd2bae5848aeb16de0be41808a1b0bb2339c6858f8b0f0e0bdc429877d12c2395c29e828f1576387a52dca5b0bb23d3450d4ca79f76004c5828d0b1756176440f8967161a329c73a8013160a35240d58be1199a33a460a8cb9155630e46398ccb1cda345c581895a982b30545f98c1d19d632e45408db11cda345c5658b9f185a2d547914ceb99d6321c7388b4f1415286e7938d43157a279e53d8c1a9f570fc40a2846d0772176468588531dca2b22673cb8517022c347808f6f1795330666689a703b6297c0a28b1b19823eec5d183f11bee275c6338dd71b320a846734fb5999a269c0ed8a5f028a30f4733838d19823eec1ca83f1190637dc64b8fae9983051423683b90cb63b9463b4fa193b627745e58f229e9b1fdc7a68f87061e29cc4ad4a51983629ee53d8ac89f5f1fdc7a64d53987a354c6294df9935a319c57a83511b313cce77c8c529a27275c66689ad1a262bd46cc8edf1e653db676c8f211cee3db476780b71bf62dcc6fc8eef19463ebc7354df99eda3b3c52e8e7717a63a2c57183b902c63a3c0058c8b19ae02dc6fd8cb5175e2e242e98e2f18da341c5d58c79155a2e8c6638a591b3d3db65dd8e7717a6174c05b8d071a6a37ea719c3cb1d5139ee35587171fa52a6e00281c71706125c54d8e331cf530365c2811b181a3aa27bcc53f1ef23db279cceef02ae022c79c8f2094d30ce46db4b5d82ae022c5ca4fb9968e332c7dc4ec39d9e32740108f1a9ef739e46fe8f7b113e3b0a4b4c9d317ba26b458d8eff100a25a456382a11bad2a2643a818317ed2a3615389671d4d32266448a0095172a045458a8d15122d745348b7514ba348c32989491916390461b8c951a221c6c6fc8b7515122a3452e8d23129230dc6888a8b0ca6046c5284df99d4637e450c8a2d0a4629426cfca0115562d6c76c888f04d6345c1c68c3d1b3e30f44478fa111aa26746608bbd1e79367e7368c53056e367c6604e15940232e468b4ea19dbe3a8264eca8119393e164fe8f8495672acc55549939cea264a5f6ce7517d93e567ca8e14933326645554dd193fa374259ace751669272654089c91f563ed2651ca811945315665c8b9e9ec339d47b04e6f96062aaa7cccf9915553da65408f689aa732e46a94fa799723e9a6dbcdb715552af655e8aaa9df33be45554faf9f5e2aaa77fceff155534c64fe8d309f9f3e547e74edb9cea3b6a718ca811c613bbe5408eee96133e545844f8793fa3e1a795c9fd1e553afe73a8ebe941f2a045074f6f9dbe3dba4d9c9b31555319e4fe8bee9d3f2a0474f4c09950230226c5ca811b153efe7df8aaa9b0f32e46c34f559cea39c27b1cf631555266e4cd8aaa9e2b2a0478a4fb395023eca7bdce751ef53b2e7658aaa97972a045e54ea79d4e2aaa6e6cdcd15552c365658b0c9a2b39d468a4d4d9cea35325fcce6d140134ee69d8a00956b2a0455a4dc1950237025caca811bf136f65408dbc9ca72a047294a8795022a1a641cc83161934ae6178a00989b2a046264d259a56349277bcedf1ded37666ec8aaa9bcb37945554dd79bae2aaa6a1ca8118593c067808a0095b739d456d4ce793fa339a689c9fd1a2533e67ca8cf89d2f39d474b4e959cea3a526bdcd2b1af53a4e73a8e929d2339d47484ec79dbe3b1a65ecd2b1979324665c8c9099cb27f46724af593fa2bd25cbcedf07492b1e4fe8ac694ab2a044e48a550f1529e653c8e6a942b29e473549bf95022aac6668a9d1cd6328c4d68b1d134a396c53c89671d4e25cc4e84aa59dbe27044dd8aa49d533aa47354ad78f0e19846ac8ad7181938b633080051c9238ac5128a2b1c59396e2178e6a96d32a045558bbb193a3c6c0108b689b872a0412b8dc298b72a0454e8f1494f32aac4e98bdd135a2c6c21789671d4e258c4e8cb27165227426d5ccb91dbe2c5c4b9895d16aa25344ed84471aa61a946d58a7910be316c72d89be990b2a042ac8639150d2c366d88a009cc327f45408bbd19ca3c9c6fb8d8b1ccd28066668a0118e6398473a8f951dbe2c346428a1518e62cec5008b971352) (ReplayFast.packedGroup 6 0x36f26f2cbd3130237947b18c33071a3c846668b691d9e2c4c66489a913ea3b2c51a8d6d1a3526a65898cc90cc23d8c619838d1bca26047908ccd16d23b3c4d48ef517a626746cc8b3d1a363d4c63b4b139ec630cc1c689811bca3bd44ba8b131b9a2f4c7b18c33071a26047908de5199a2da47678e9f1b5e39e46118c7d0a562e4444f8d1b16ee0ae41ed8d2f1fbe35240a282f71e322ad46888b83150d37366e6856d1eaa3662765c89f1d952cf659e889f1a993d8e6d78e95987214ac63e8c231cf137966d78e79184631f4562852a97a726045e98de5071a3c8477a8c3d041e283c74a89811e42283c1078f63164a26bc74b4e9597ba26a474a4de59b5e39e46118c7d0a5630cc61c4e959d2e3a545938b2501e6366405d8dcd134237925e9cdaf17a636bc73c8c2318fa14ac61c8ac518660e3461e83db1d5226646978d1b19d233cc19083b908da2fea5e9cf17184639e2632cc651845307660e8e7698cb319463e4e779cee2f4c5fb82b31a0d2fde5fb8bb11f6a2a1427e8b73171e2e64745895f12ba2e34531869d17c23eec5d18ae31312106c7178cb51bf62ab45f48c6d16b62ebc52c8c8b17562f5c6cf8bbd1a6a3cf41c68c3318f23e845fc4bd7966e2f5a5f0ca851f6a298c27e8b7303562f845e48dfb82c63ed25fbca8517ee3ed46fd89911cce37dc66381ab1c362f8462e4cc79bf6264461e838d17ee399c6fb8e8b150a1a747da8a6309fa2dcc7dd8cc717462b8c7178cb517d231b46948b5b175e322c5d58a5918f2367c4ed8e31169e2a6c6074cc79bf63ed454284fd14c63a2c34e8fbb198e2fe461e8c3493233a2c542869d1f6a298c27e8b731322304c0058cd7198e3eea6fdce7717a60acc6834a85950a39dc6fd8bf71f6a3a2c53181151f7e38c45f28df7169e2dd4691800b19ae30145db8a5915ca3ed4531811517ee2f946fb8fbf1c622d3c5ba8d230ca62b8c4b88e771bf62c3c76c808113322acc6e68bf9175a30cc6a5899d07192b965728531019632245e28c331c660e325f2cae31cee37ec76c8ef5071a30cc5f2899917f12f9676c8ef5071a30cc73b8dfb17ee3a2c7338be517ee3ed47df8e31022a3a2c6a18a15089214c40688a4297cb3c9c572853119113efe5fb8fbf1bee2f945fb8fbf1bee39dc6fd8e8b1f6a04545318ae3133202dc5c48a271f6a058c5fb8df7022a298c4a881ab17c22d747464a279f760fc469d4be597122b967458fb5022a298c73b8dfb15ca06ac5f08e1b02c63372572cfbb15ca0fc461e8c351911386e4a88b5d1f693efe73b8dfb15c63b6477a838d18663efc733899917f13efe76c8ef5071a26446198fb5022a2b8c7458a150a62034452183831756385250ace77191237ea4c8cbf71f6a24446c58f26976f3a2c5c48d2897ef39dc5e98bf70566341a63dcb4f18f611f47334bf79f6a04545fb838d18662edc7da8e8b163639dc39589911bf62b8c4dc8971142a14c46668bf9135a275c4cc8dd705423efc5fb838d18662fe46668e8b142a14c47da81630e56298c0688fbb0cb606ac70d8be517c2289c66e8d9b177a3e1a7dfcfbf16ea2fa4005894919ae30dc6cb8ba31cc23e145d98bd118f13efe4eb8e67169e3efc6cc8dd1100a3f2a63ccc3317f22c347808ef6942b39dc4c88dfb17ee0e346198c889f0f3e1c64149919d161a745fb838d18663ed45718ce91c5e2fe40058b5b13ae335c5868f011322266a5fbcfb51cee3a2c5fb8dfb142a34d434e872b15c633a465a816318da38bc0058c8b175e2ab45d58cd714b231e45d18cc71b3d285673b8bd30566341a5fbcbf7187a2b8c4cc8a1497ef2e3c5fb8fb51db23c846c58f711eda3bd45448adf1f6a29745878ae312e237347658bad1a7603445f84a899512194c7da8ed91e42362c5d88b0f1ee2313473b8bd3146a2f1c4fa89bf15b22b8c4b88dcd175a29b47578f810aae2d946928c5314021d1c52e8163016e1d245e48c2f1a0e002c32980d11ac92a267da8a891db23c8452e89c89ee3285473b8bd31ee20acc6834f719cee3dc46fd8fb51a6a3e046f18e6a9ee33ed473b8bd31ee2341c53189d717223b6477a8f211712259c77f8b4f16ea3024691800b19ae26465c88fb514c63a2c7dd8ba312e62e5c4c78ae292d32e8c5d68b969dff3bfc7354fb59cee3ed44698dfa9f6b3b647da8c33071a3bd47908e8b12d2264461e8c771cd6323c34e81db17b20ce44b98ed918660e3477a8bb31bc62d3c1e58df70aa2344a5eccccd157a2d3c5bb8bd913b615442178df897b337dc7b48dab18a62d6c5c2811b17b23d62647ce7717a60acc6834d298e56297c6c849919cee2f4c4c882b31a0d26464b48ed91f6a30cc1c68ef5132237dc73584431d161a744b98ed91dea3c8469483391dfe2d3c5bb82b91d3e2b5c66b8c8f1746344c5d98ab505ee342a647ce8b14be323a4c8ce8b12d23b647da8c33071a3bd47908a671f661bc44c881ab185629346948db71f4d29367da8c331cd60e326dbc33917660f2c6db8b4d169d3e9e1f38da492d325a41ed8d3a92c32bf46a549699cee2f4c4b482b31a0d3e0e2368817077225847c14ab59cae32947a98ab492d33ed4619838d1cd639dc754896911a637ea633cba307e2319c6fb4dcf93b62d442ea8de49aa730cc1c68bab089214146a949699d163b64619838d1dea2b8c4dc89691d16))) (q (q (ReplayFast.packedGroup 6 0x14ac55e8ac49e6730747198ecf1e66314c75483e71cf62fcc1ed8fb31a762b1476d8cca9e67314c75483e71cd638cc7678e7b1e6630f46148ac5183a14ac5a68a61199a2fcc4d38b4313de3f3c1538967014630047538d2116de26946658bbf1b4530a67358e33157a3b3a629cea91c663b3c1ed86cb1f6634ea799cc1d1e663aa41f38e6b1c663b3c73d8ccd18a623ac6d282b118523f447358abd1d9d3f46562852b1f9e30045c48b6f102e3f42629ce331d9e0f6c7d98d3a9e6739ac7198ecf07b63ccc3a78d2b1a76314c1538ef89e670f6c7548e6b1e660f9c73d8e691bda2aa2734ce69137e37b47314f3397661b2c6958f331a7537b627d88151bda31845bd8e331d9e0f6c7d98b891a7623ac6af4aa99d520f9c7358a611cf60f6c6d18da5134a2e8c4758d2b1a76314c4a6897315523dbc64c4e3394c239ec1ed8e331d5a2ddc4ce8ea91cd60f9c60682b9156a301c7ef836701fa13946528abf0a56198425a81911a5634ec5be8c7d180a276c6118da31b4a294c52b8ba30de23bdc15c8b77170a2d6c5168d710c360d7456a4ef798a6253477b8f0513c9303675483e71d5a2ddc7198a611cf630343308005096a30147158df11b46294c52b8a9d1fa63a1c2728dab170a2d6c08d8a2d1bde18ac30d803d1af936ae6068e7b1d520f9c7198a610cc230146d18a9d1fa6139461e8e6b1b563bac6644dab87b634ac69d8dab18a5303661e8ea907ce39ac7568b771c66298473d83db181a2a6460e8ead1cf62ddc6068c3d1d5238cc6668bf307b60ac427d8e2b191625847e984e51e3a286466985d91a5e14ac6658ebf18012a666d18a9d1fa6139466985d91a5634ec6d58c52933b271c7354ead87b63ab4697852b18fa308c73c8d2b186634ec4ce8c3d1c662eec73d8ea91cd62a6415884fb102a30147158c371b7e33d457c8c3f1a9639dc6668ca514323c6c5d58673152a2d446298d95139e31526a5ce69137e352c56c8bad18a62d544a68b170f2e2b9c58a8d86953330741ed8ead1a7639ac4ed8ea907ce34bc2958c7d184639e4695899d187a38cc5308e7b17e636946d18ba30de22a747e984e515323c74243894906422b5461b87f319a52a666658a990ce6314c4a68ef71e0a2b9c683896f0a6a26ca54ccea91cf60f9c7198a611b462a747e984e5133a30f465281910872016c56a4ead933a30f47198e7b11d63ab4719899d187a112473d8815186e334c63088eb1d522a645c48d5a9d5b36941f38ea8933b267475449619be225824cecc1d133a38cc5308e7b199a2fcc1ed8ead07ce26e47128c1d137231f46118ead133a2fcc1ed8aa519963b846978d531fbd389669d8bf9158a332c75f8c0116e21cc43158e25175614144dd8c529c4b301c712861b0cc23bac7164aa593b633347378aa51e1a3c824dccead07b614ac61c8d2f158a354c7ef499d87b639ac4ce852b187234bc5628d531fbd267673d8e331d520f9c1ed8c7d1846267463e8c231c6639ec6668ea91cd6269c1f38e79171236544dc88d31542364c4ba8f991d6216d45c8899702c6249c773499d9db634ea5dfc2b119162efa76dce7914c22e2455085b507e204546874f0d941e3b6c78649bb962e38cc73d8bad13761d344ce89bf17023d3a7efc3db1a5e3f7c5624c0794c239ec7548fd307ce26fc5c08da3180e34427efcfdf130a3aa41f38f171d520f9c5308ccd1cd6276c7ef8985137e2e046d184fb102a352c6308c371a22334c7128b751532373c47583f1187a2bec6118e791ac22e6c4b4896f12ea2fd46834d61971235826e7cb891ab53c5e7e984e519a619840028eeb1f6d2bee57d8f16930b39ac4c28c3d1cf6328c5de89d70aa2373c57a89ad199926164c2821705123f4a6e7ce7b1946373c4d68ccc9b9f2ef44e78dcf177a39ec651855113ae33944e08ef51b320e2c66649c19cf6328c2a889bb13823b1a739cbf3183936be6d78e72930b3b3c73d8ca3130a39ac5a68a8c930b274c7354f3993ae154457a4e7b9cf63ce476749ef854e33e279ccccd1e7227bc4c28ed1187a2ef458d8b431cd62d344b382a71f9e35ec65e8ea70c6625944cf8e9b1bb23ae42704f39983a3b4461e8f39177a2fcc7908f6916c22f7459f8ac519952cfe7678f21168e2cfc64e8f611d7e2b6c78d8b4b12be257458d8dc71d6e25946ec4b619e423da47678fb3957a39aa768ced11f663c82758ce791bfa3ac257dcebf15f528663158a1916e2186c5b08d44958f1e6468a49d5837627545634b17962e069c5aa8c909d1f14fc5ba8a5d02c63a3c4a48c370ca63f6c6f88b811a223254740871b00e639042248afc9c8314fc5ba8a5d02c63a3c4a48e411916194c54584fd1d452a864698aa09b5f36bc6f2838d18663a52632cc651cf137966f28bd31b5e260473c8c231e2e3de451a84391eae002c6648cb511a6346a7abc9811ef228d47908bd31bca36bc73c8c231e2e362c7ab4f799b5e39e46f28c231e2e31f42958f791b7a36bc73c8de518463c5c4c08bd318fa14ac7908a5d0e8e362c6918949158a2c1432989bf13022f4c6f28daf1cf2308c78b8c7d0a5632ec61c87471e42362c77a8f2515b2314c370800f1a922f6c68d4dbd87b634ba7bccb7311a6346a65dc7471e42362c5ba83db1a5e3f7c2248cbb146a2e0452e8f7899772dd465d8949191630dc6888ca51706) (ReplayFast.packedGroup 6 0x25cc59d8b4f177a34547498b9d13ba38645de8b3b135e3a4c4ca89b51e461ffc74f8d311f9527764d78b3b19f2377c4ee88c313a9350e1ed8d2a98fb2dd47704b4f999a2fe45a78c7d1a86341c56b8c4716362ecc2178f2718120fc47d38fb705612b5e6518c7d97f230e45ba8b4f1ce6332c7dc8c7d15ae341a63ecbf918722dd45a78e7319963ee46838c7d135e26544b988d31d622ddc59d8b9d0bb2297c70c89b5158e03ec6ef81bb1d25297e52f89af132a25cc59d8b0919f227146ee89650386028c75289d71bae348471f89a51f962ccc0688f5119a131f61ed8d2a95af2b5c4698eb1187214ac63e8c23135e2c6c2178e9101f6340c4ba8f989d23297c5d982dd0bb22ddc4d78b3b1a423a445c88c971ab21e1c5828c0507e232b46e18da495af0f6c6954d5996ee356264bcbb316ee325c5648ad7156a0bdc5ab4d5996ae35643308f8e99a329ec6684d07856636ba5a7cccd169e341c4d78c3916ea3ee45fc89731676284c1ed8f991a5614c45338b4f14260f6c6958bf913b6176472b8d0a93b7284c1ed8bf911a625cc68389af18722dd47dc8f9913b6259c5a78b8d18662cec5738e6f01f63a4c748898f1f29299e6a18c4716362ecc2178f2714ce0fc439580fb07ce3a445c88d0e94270f6c6518a131a0e2fe44d7899518722dd47dc8973169e34ac59a85310a562cec52f872b1e4627146ee8e19141e2c2467c8a951f963a944b281c316e20dac22480d11ba638fc6eb865b03562ccc4d28ee5190a3c4c5644a139a0e2fe44d78c3916ea3ee459a8b3b1d2634544eec99512e638646ef8cf913ba23dc6eb4b3592e626bc59d8995136a2b1c6ef81bb01f63a4a5a7cccd1872341c4d78b751f722fe44b98b4f18662fe459a8b7714260f6c69585d9028a395c2368d67179e2d6c5c88b0d13362fd44f24a1387b62cd461c852b1426341c4ca8b751f722fe47918a0f1f960ae44e28c0116ee2cec6958e19028a2c2454a8ea512ca17f46ec88171f922ccc78c82f7190a34425a7cb4f1a86334c65183db1f32311c6958145054a26bc59d80fb124e3484733874f1f05334e6198aa09caf0f6c69585d916ee1e1c0af82f71cae2c6c5d98cd298032cec56381bb1bbe10bc58d4b3598662a826efc9c51f3e377a509cd0717f2284c6668b751a0e2fe461c852b166a30045b88f7b167634544d78e9318fa308c4ca8fb912e6028c07d8cf91bae2e2419e89e512ca2ecc4ee8d2b14ea3c146f08d990bb239bc4bc8b2f1cce2ccc50e4a13999a30e44d78b3b1d2625cc4ca8b751f72345450989dd01f6375a683cb751dc13dee61c852b18fa308c1598f7b1a0d36be6d78a311ecd2dd65ba8dc11c6235f463d89b114e62fe26e0cc390a562dd463e8c231a86370451c8c4714ba2ecc2e0842f1a563c9c1f38cf31db529766668b751a86311c52e8dc1187214ac4d38b09152a300c7a18b6d0c56002c32989491c9234f45158df3144a0f9c2548f2719063ebc5fc4a3996ea328a604c5c11a552dd65ba8bbd1c6235f43068c09136228e479c8bf896eb37045ba8a5d1e4930ce6198c64952b2a5473b4ee198663b8460e4b0d9c662c325fccc3317f130e66198c38990738cc6414d2b986634aa600cc0118393a964af8ea492bb25744af8dc89807300c60e4c7b969e31ec73389f507563daa51cca391ccd3ac66198c390a563ac463e8c229b8337046be8ce9199a30cc66e8fd70016335c32981151bea30cc4b98cdd0016335c32981150e56297461b83db12ce276c2178d2b171233ec6c88ba301a20fc44b48a59172e325c7938fdb0baa2f2a61bcc331cee2974395811519ba2dd44a48c371a7a002c66b865302c62ecc6698ba51c6625cc298850519f611246c88f0107e21ac464b8a591cfe319c60d4df59a86328c1ed842f1a563c9c1f88cfa9afb35f47184fd798662fe26bec42f1af933a66198c390a5633a46198c390a5631941ed8d2b17123f5c6368df499d3350c1ed8d2b19d230cc63283211bfa311a674cce91be92e966958ba5078e322a669cd1119a62e045c18b9509ca394a7ebc5d911a63f5a6becca318123c8a645c30106d6322c6be4dfd87722e2446989e51dca11b46fe4dc19b8227447188b731e2a33325b9cc3317f137066198c390a5637045b98bbd1c6231f44d88f2b18463ce46958e791df2362a78acbbd13623ce458d8d8a93af26c44eb8dd693a333344e88c33163633740058949064234f46518b751e2a29a24e8cc3317f12dce6198c390a562dcc63e8c2296e7333473b8c331cf2370461c852b16e62c6c54a8ca31e86002c4a483211a7a3c545344ef99c663be44698b89161a291c7eb4a6987b634aa58dc9a712e62c6c4e88a689e2b30cc73b8163187214ac54a830106d635f439880f714aa3c5431c8a9f1d1d37066198bf896e72dcc5504c8b99160c84005873101ee29545648dc118b6125c7474ca39a863c8a6c5cf231b163f2a619cc331c6738cc1c64cdd82c6337251dc0a317b93c967928653147538ce7198ca3135a274c73549ad9cd626b45938e331946396c4b38ea6935b38cc6518e5b199a26b467c81c31cd629e44b18a6916523e62719ce33138e39aa719ce331d9e39ac5a68b1d199a269c5a189ef1f9e028c7998b471a423a445f68ec31e4226044c188d3056625946848dd91d6a0752799ce331d9e39ac7998c2318fa)) (q (ReplayFast.packedGroup 4 0x2fe455e8f231f3e30644c94d2b9a5630e46198ee11ce6332c5dd8bf916ea2af46d78bbd14aa298c5f54d2b87b634aa5ddcc331dc230e47398ccb17f236bc5de8b7517762af466e8df713620f6c53988d31a563f2c5228eb09dc330cc7708daf16ea2fe455e8df70c6a155c6ef4c3398662e226d7cc391b5e31746d78ee1152931767398ccb18ba3bbc4d34c5d87b634aa5f5c8d31d613bbe5fc8b75157a3bbc52a8a6311a63ac2531c3f114c62fac62e8a591641269e6668bf916ea2eec4d38cdd07b6234c6958eb1157a37dc5398fcb1b16291266ecb75014a0a9c6fb4ee196ea2fe455e83db1a563b84777872b07e214c408a8d9719b92a566668b751b5e2fe455e8ee11bee02945318c390a562a545b68be9134e2dd45a18cf9047630e42958a950e560f6c6958531157a002c1908cd71ba60dac7e58ee51a622b226d7cc33056636ba5c4c2b31b5d30ce7708c3307b634ac5ba8b8913ca2a845fa8a4718da2eac7198e1494ab1b2c3cf8a549bef37dc5284c19804205cc60c4f9f96ea3e7c4e28f2316d225726cbc00b19ae365a60ccc1918993bbe7778f2296eb333461c8b751f7231f45a78bbd167626bc7498ca3132a25cc07d8f98932b26bc59d899517ba28ec07d8cf912c6272c6eb4ca3999a328c6a18c7d135e30e45ba8fb917f2) (ReplayFast.packedGroup 0 0x199a34ac4d78b751686))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000001000040081049000000000000440000000040400020400000220 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000001000040081049000000000000440000000040400020400000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
    exact eq.mpr (j15.mpr trivial)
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
  have b20 : plus l z d 20 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ _s 19 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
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
    exact eq.mpr (j14.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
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
  have b102 : plus l z d 102 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  exact peel_all [5,9,34,41,58,66,102,106,156,159,162,168,175,186,204,234] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b20,b29,b33,b51,b53,b78,b79,b81,b84,b87,b93,b102,b117]) rfl
