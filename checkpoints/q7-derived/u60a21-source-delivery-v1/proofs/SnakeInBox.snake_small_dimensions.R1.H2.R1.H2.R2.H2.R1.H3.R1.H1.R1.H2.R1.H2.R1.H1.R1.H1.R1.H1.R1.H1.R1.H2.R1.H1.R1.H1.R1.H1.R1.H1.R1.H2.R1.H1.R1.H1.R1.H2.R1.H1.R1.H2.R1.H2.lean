import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 708149458509379421723259224078)) (leaf 57645927)) (.fork (leaf 1129066605497276867736515969096) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 4227425) (leaf 812149115899509319876720754696)) (leaf 250)) (.fork (leaf 70927023825015) (leaf 113810124955783)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4342039)) (leaf 120407194820635)) (.fork (leaf 95115071037453) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 54499815)) (leaf 4407803)) (.fork (leaf 101715094462601) (leaf 4210947))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 56154801)) (leaf 4309253)) (.fork (leaf 4489679) (leaf 58384695))) (.fork (.fork (.fork (leaf 4260137) (leaf 54843921)) (leaf 140204444672231)) (.fork (leaf 583) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4563499)) (leaf 461765157637)) (.fork (leaf 693292364427837485998026178580) (leaf 463107498759))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 841863304062557166928214392852)) (leaf 827006209390692394298373619726)) (.fork (leaf 24740152582149) (leaf 42280214599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 688339999733990172990103502854)) (leaf 98)) (.fork (leaf 453979579121) (leaf 53746059))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 140202699514015)) (leaf 4424093)) (.fork (leaf 1188499817268455153417153937504) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 673482905652448238364382052364)) (leaf 131407277777123)) (.fork (leaf 66526426865689) (leaf 4424081))) (.fork (.fork (.fork (leaf 4424185) (leaf 103916265447477)) (leaf 4243739)) (.fork (leaf 1228113899115955198964373258352) (leaf 123709622395033))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4489713)) (leaf 61026049810447)) (.fork (leaf 4440475) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 57285435) (leaf 66528305913909)) (leaf 67626341195803)) (.fork (leaf 4555177) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 4342101)) (leaf 111610833232003)) (.fork (leaf 4432411) (leaf 69825364353055))) (.fork (.fork (leaf 35738356211743) (leaf 742796666782183246296282071052)) (.fork (leaf 4407759) (leaf 53331750363153))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 451026428647)) (leaf 46732801122309)) (.fork (leaf 732911281978543932467369525284) (leaf 4522493))) (.fork (.fork (.fork (leaf 4538837) (leaf 140204310323383)) (leaf 103915996749877)) (.fork (leaf 4407711) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 130306155323469)) (leaf 114912724066449)) (.fork (leaf 139103322218653) (leaf 39192829977))) (.fork (.fork (.fork (leaf 4440523) (leaf 85218258296859)) (leaf 435857973953)) (.fork (leaf 61026049810471) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4522453)) (leaf 69823350956063)) (.fork (leaf 4522423) (leaf 4325687))) (.fork (.fork (.fork (leaf 51809779796) (leaf 1158785629363652716749034913876)) (leaf 1084509830362490931463398277174)) (.fork (leaf 46734143692805) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 990414902064898750246649167888)) (leaf 4399639)) (.fork (leaf 123709890896077) (leaf 58384657))) (.fork (.fork (leaf 57056031) (leaf 48185458718)) (.fork (leaf 141304358772929) (leaf 136904298930391))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 35736342749209)) (leaf 134702322458677)) (.fork (leaf 141304224751841) (leaf 4391243))) (.fork (.fork (.fork (leaf 4292893) (leaf 4465183)) (leaf 119309428007063)) (.fork (leaf 132506789388457) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4342041)) (leaf 822024830477183337389646970892)) (.fork (leaf 113809185431687) (leaf 4391245))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 47832447000599)) (leaf 4342019)) (.fork (leaf 792339658304644129070137081888) (leaf 132506252353741))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 447939044063)) (leaf 140202833862815)) (.fork (leaf 137997233119323) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 54352341) (leaf 1129071441495734758279226654792)) (leaf 125909315919971)) (.fork (leaf 101716973494325) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 4505991)) (leaf 30238650343447)) (.fork (leaf 448207512287) (leaf 141304224751857))) (.fork (.fork (leaf 140202833862871) (leaf 65424633258007)) (.fork (leaf 457066963705) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 1109252612881106658073752371264)) (leaf 52229017165851)) (.fork (leaf 4374801) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 46173003905)) (leaf 4596271)) (.fork (leaf 437334549187) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 625)) (leaf 4260161)) (.fork (leaf 50601672770) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4555255)) (leaf 55433817)) (.fork (leaf 35738356211759) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 140204444672215)) (leaf 56171187)) (.fork (leaf 4391295) (leaf 4440517))) (.fork (.fork (.fork (leaf 4489723) (leaf 836910939368709853920291733522)) (leaf 34637770743823)) (.fork (leaf 1223161534422098876556561989742) (leaf 4506027)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4522395)) (leaf 114912858317001)) (.fork (leaf 4473319) (leaf 4456929))) (.fork (.fork (leaf 109411004637315) (leaf 38655893521)) (.fork (leaf 139103053652125) (leaf 53332555735117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 40266702889)) (leaf 4440531)) (.fork (leaf 92918464454791) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 138005287166179)) (leaf 1163737994057491022557568221270)) (.fork (leaf 53332287348809) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 53331750395921)) (leaf 4210999)) (.fork (leaf 56187573) (leaf 4456873))) (.fork (.fork (.fork (leaf 4571561) (leaf 138003542139035)) (leaf 106115691372703)) (.fork (leaf 132507057627309) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 119311307448473)) (leaf 127008023060679)) (.fork (leaf 48051224604) (leaf 56498907))) (.fork (.fork (.fork (leaf 4325659) (leaf 141303419248833)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4358501) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 117110136348821)) (leaf 99513654485013)) (.fork (leaf 120406926319643) (leaf 53188935))) (.fork (.fork (leaf 53017886822) (leaf 452771472107)) (.fork (leaf 4301323) (leaf 48934106603545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4407723)) (leaf 137997233119347)) (.fork (leaf 4243837) (leaf 4211015))) (.fork (.fork (.fork (leaf 455724622579) (leaf 693292363247137775041065943048)) (leaf 91819355463811)) (.fork (leaf 76425118900227) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 136903762043093)) (leaf 1158785629363639204299945443412)) (.fork (leaf 112707257344069) (leaf 4456897))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 657)) (leaf 141304224751809)) (.fork (leaf 455456154355) (leaf 119310501748873))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 1084509830141125496230477217846)) (leaf 136905775440087)) (.fork (leaf 57662313) (leaf 4243789))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 633)) (leaf 4260129)) (.fork (leaf 4497955) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 1247920940039705221737177874552)) (leaf 55958169)) (.fork (leaf 53332555767837) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 136905372803241) (leaf 1247920940039705221737177612408)) (.fork (leaf 1010224360840251973481320841240) (leaf 140200686117023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 66526963769429)) (leaf 35736342749201)) (.fork (leaf 673482905652448238364382035976) (leaf 47245819920))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 464584073995)) (leaf 671)) (.fork (leaf 53959077) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 649)) (leaf 123709622509769)) (.fork (leaf 58022805) (leaf 4276531))) (.fork (.fork (.fork (leaf 49796268086) (leaf 4407779)) (leaf 55827081)) (.fork (leaf 4227373) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 103915728511021)) (leaf 53332555767885)) (.fork (leaf 58384725) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4260113)) (leaf 732911280207620468745741565960)) (.fork (leaf 37934560485379) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 141304358904033)) (leaf 55056939)) (.fork (leaf 4309329) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 66526963769417)) (.fork (leaf 53778831) (leaf 57809787))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(monoC true 28 8 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 466060649233)) (leaf 99509627953173)) (.fork (leaf 120407060602907) (leaf 4342113))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 106115557138605)) (leaf 841863303177095435342177665044)) (.fork (leaf 118208171548823) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 454113813233)) (leaf 4407743)) (.fork (leaf 70926889607261) (leaf 44025258081))) (.fork (.fork (.fork (leaf 43756789853) (leaf 123709085573321)) (leaf 4268551)) (.fork (leaf 871577492225609516479488393248) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 35738356146207)) (leaf 70926620958785)) (.fork (leaf 58203051) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 58384681) (leaf 132506252353737)) (leaf 74225826193411)) (.fork (leaf 83022322917507) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4407755)) (leaf 1188499817268446144018875940960)) (.fork (leaf 66527500738601) (leaf 1104319288916514748262167855166))) (.fork (.fork (.fork (leaf 4325685) (leaf 4473257)) (leaf 4522419)) (.fork (leaf 615) (leaf 92919001391241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 50064736314)) (leaf 140204578857083)) (.fork (leaf 4571573) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 4506097) (leaf 4440525)) (leaf 53332287332425)) (.fork (leaf 931005867408065628105368862776) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4260159)) (leaf 454248047345)) (.fork (leaf 35737416622125) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 58384741) (leaf 585)) (leaf 56351433)) (.fork (leaf 123709622493385) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 67626072694811)) (leaf 69827243532351)) (.fork (leaf 99515801968661) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 1228113899115955198962762645616)) (leaf 136903762026697)) (.fork (leaf 4243835) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 97318389293101)) (leaf 134705544077493)) (.fork (leaf 4456905) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 125907840344261)) (.fork (leaf 99517413531813) (leaf 127004935774343))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 1049828770395719859609753681960)) (leaf 4210987)) (.fork (leaf 1252872095844639916863203786938) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4268551)) (leaf 4358453)) (.fork (leaf 141303956250817) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 469148033815)) (leaf 130304007577645)) (.fork (leaf 53330676293663) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 106115288703129)) (leaf 121510062301261)) (.fork (leaf 131407143526567) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 118209782145159)) (leaf 443509318355)) (.fork (leaf 55528894341157) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 135805726941411)) (leaf 123710025162911)) (.fork (leaf 95111849812011) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4358443)) (leaf 85214231765019)) (.fork (leaf 57613155) (leaf 4227453))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 55024167)) (.fork (leaf 68726792233005) (leaf 4522393))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 57072417)) (leaf 139103322218701)) (.fork (leaf 1010214688548219814063071363096) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 4243787) (leaf 4506057)) (leaf 136901614280857)) (.fork (leaf 655) (leaf 140203907735759)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 457335431929)) (leaf 469282267927)) (.fork (leaf 1143928535577249675705230868558) (leaf 4571551))) (.fork (.fork (.fork (leaf 4571585) (leaf 49259331630)) (leaf 4325657)) (.fork (leaf 54532587) (leaf 95118829920301))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 123709085556937)) (leaf 4530727)) (.fork (leaf 1247920940039705221736103870584) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 87421711769627)) (leaf 4522465)) (.fork (leaf 138003407855771) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 112707257475149)) (leaf 42336097181701)) (.fork (leaf 123709085556881) (leaf 4587991))) (.fork (.fork (leaf 4424177) (leaf 53002939)) (.fork (leaf 4456887) (leaf 95118293082253))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 133605898084451)) (leaf 1015176725534081272640691126410)) (.fork (leaf 4489697) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4506029) (leaf 443777786579)) (leaf 4571537)) (.fork (leaf 68727597867061) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 92919001325703)) (leaf 448073278175)) (.fork (leaf 1079557465668652625655670014100) (leaf 57826173))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 53332287348761)) (leaf 41877512257)) (.fork (leaf 1059748007188411278803332268172) (leaf 66527500738633))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4489645)) (leaf 4260193)) (.fork (leaf 132506789404841) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 4325757) (leaf 141304224768237)) (leaf 69827243728959)) (.fork (leaf 4424129) (leaf 95115071168557)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4325653)) (leaf 127005875314855)) (.fork (leaf 31339638497305) (leaf 132506252353743))) (.fork (.fork (leaf 4407791) (leaf 1109271653573446052925511303232)) (.fork (leaf 114912724033613) (leaf 70926620958809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 139103322218709)) (leaf 124808194449539)) (.fork (leaf 469013799703) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 53332555702301)) (leaf 85218258313243)) (.fork (leaf 747768376060085868192602570766) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 140204578889967)) (leaf 53330676293649)) (.fork (leaf 45636067449) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 112705378295877)) (leaf 4506063)) (.fork (leaf 4309265) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 14844950634499)) (leaf 639)) (.fork (leaf 990414902064898750246514917392) (leaf 133))) (.fork (.fork (.fork (leaf 56367819) (leaf 119311441666201)) (leaf 463241732871)) (.fork (leaf 4473315) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 5021876)) (leaf 4571547)) (.fork (leaf 29138736029701) (leaf 4334095))) (.fork (.fork (leaf 135805190037703) (leaf 69825498701855)) (.fork (leaf 54494462076) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 139105067032699)) (leaf 1247920940039705215139034103928)) (.fork (leaf 51407077454) (leaf 43085619283))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 643)) (leaf 112707257376845)) (.fork (leaf 4260169) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4424089)) (leaf 121510330736837)) (.fork (leaf 57105189) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 450892194535) (leaf 53975463)) (leaf 119311441764553)) (.fork (leaf 35737953558581) (leaf 4555249))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 140202833862863)) (leaf 4555181)) (.fork (leaf 99509896388629) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 437468783299)) (leaf 470758843163)) (.fork (leaf 58384761) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 58384737)) (leaf 101717107974313)) (.fork (leaf 99509359501333) (leaf 24740957921293))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4571563)) (.fork (leaf 5014110) (leaf 123709085573325))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 1163730740281207899548793618518)) (leaf 4522397)) (.fork (leaf 70927023349823) (leaf 4374825))) (.fork (.fork (.fork (leaf 4563499) (leaf 47380054034)) (leaf 727958917284696619459446849542)) (.fork (leaf 473577759523) (leaf 133606166782051)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4571571)) (leaf 66527500640329)) (.fork (leaf 4489725) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 4506083) (leaf 95115071037483)) (leaf 43488321625)) (.fork (leaf 4210967) (leaf 135805324288227))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 4358445)) (leaf 4325661)) (.fork (leaf 4276565) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 1105924)) (leaf 58384669)) (.fork (leaf 1163737994057491022556762914902) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 86322064891931)) (leaf 4456953)) (.fork (leaf 4588027) (leaf 5014111))) (.fork (.fork (leaf 123709622493337) (leaf 26941189365777)) (.fork (leaf 4506061) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 51132727140421)) (leaf 68725718556749)) (.fork (leaf 130307497500845) (leaf 460288582399))) (.fork (.fork (.fork (leaf 673) (leaf 1010224360840251973481320742936)) (leaf 1054795642494563965795006758954)) (.fork (leaf 52212482138) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 114912724066501)) (leaf 45631544647683)) (.fork (leaf 4522451) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 732911281978543932467369508872)) (leaf 4309293)) (.fork (leaf 101716973658265) (leaf 4571565))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 45099130993)) (leaf 66526426865737)) (.fork (leaf 44535388905489) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 737863646672391243276268879882)) (leaf 473980461859)) (.fork (leaf 101716972740661) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 34636696870927)) (leaf 673482905652376172523805573128)) (.fork (leaf 127007083520135) (leaf 4342033))) (.fork (.fork (.fork (leaf 40132468775) (leaf 4555257)) (leaf 136905641074869)) (.fork (leaf 4522421) (leaf 4260151))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 124807791796355)) (leaf 4489643)) (.fork (leaf 42334217707533) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 53762445)) (leaf 4227333)) (.fork (leaf 132505178595533) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 140200686117047)) (leaf 87421443301511)) (.fork (leaf 141304358969569) (leaf 451160662759))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4243805)) (leaf 812149115899509319876720771140)) (.fork (leaf 4243763) (leaf 4342045))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 97318390276241)) (leaf 4587989)) (.fork (leaf 464852542219) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 4292941)) (leaf 4358451)) (.fork (leaf 140204713140347) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 688339999733990169691568619526) (leaf 138005018534011)) (leaf 53942691)) (.fork (leaf 4374813) (leaf 41743278143))) (.fork (.fork (leaf 44535523156041) (leaf 18144022437911)) (.fork (leaf 53331750395977) (leaf 4456951))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473337)) (leaf 54876693)) (.fork (leaf 58384665) (leaf 4235779))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 58039191)) (leaf 599)) (.fork (leaf 4227417) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 67627817787491)) (leaf 58384685)) (.fork (leaf 4456839) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 4538779) (leaf 136904835899561)) (leaf 35736342700049)) (.fork (leaf 807196751205662006868798095366) (leaf 42951385169))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 53286355050)) (leaf 87420906365063)) (.fork (leaf 647) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 55450203) (leaf 70927023824991)) (leaf 31339772813337)) (.fork (leaf 55073325) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 55040553)) (leaf 66526426882133)) (.fork (leaf 4588017) (leaf 4243757))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 990414902064898750246649135120)) (.fork (leaf 35737416605737) (leaf 4374811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(endC h 11 true (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4440477)) (leaf 53332690001951)) (.fork (leaf 4210971) (leaf 56711925))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 18144022454287)) (leaf 56138415)) (.fork (leaf 136901614297269) (leaf 112705109844037)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 136904835915945)) (leaf 122608365592731)) (.fork (leaf 443643552467) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 4489665)) (leaf 141304358985919)) (.fork (leaf 4424161) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 4227369)) (leaf 439079592649)) (.fork (leaf 4243795) (leaf 54483429))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 132507057823917)) (leaf 792339655980340863884071403552)) (.fork (leaf 4276533) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 35736342732825)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4358441) (leaf 26941055115281))) (.fork (.fork (leaf 53565813) (leaf 139103053717709)) (.fork (leaf 668530540958600925356459376646) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 881482221023039860632889884708)) (leaf 4587977)) (.fork (leaf 792339658304644129070137147440) (leaf 66528440295513))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 69823216607263)) (leaf 4555235)) (.fork (leaf 121509793800269) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 767577834835439091427274276902)) (leaf 4588001)) (.fork (leaf 99516339658901) (leaf 442032743119))) (.fork (.fork (.fork (leaf 53926305) (leaf 7129)) (leaf 24740957888517)) (.fork (leaf 473846227747) (leaf 118210990497927))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 57990033)) (leaf 44532435656719)) (.fork (leaf 4276505) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 58384705)) (leaf 4473301)) (.fork (leaf 56908557) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 56875785)) (leaf 931005867666333555936184696888)) (.fork (leaf 641) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 112706183635021) (leaf 52228882915351)) (.fork (leaf 35736342732817) (leaf 1025081454921766890906921844766))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4374837)) (leaf 70926889607285)) (.fork (leaf 53330676293661) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 57629541)) (leaf 70926889394241)) (.fork (leaf 140204578824383) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 58219437)) (leaf 110512261111943)) (.fork (leaf 4325729) (leaf 58384765))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 109410601984131)) (leaf 54335955)) (.fork (leaf 56531679) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4243741)) (leaf 43432789811215)) (.fork (leaf 127008828317795) (leaf 4227345))) (.fork (.fork (.fork (leaf 4456857) (leaf 99517815234611)) (leaf 139104127393965)) (.fork (leaf 55530505150469) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4440501)) (leaf 4596271)) (.fork (leaf 464449839883) (leaf 53328528777233))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 14844413698051)) (.fork (leaf 141304358985975) (leaf 70927023743041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 841863304062557166928214507588)) (leaf 48934106603603)) (.fork (leaf 4276503) (leaf 55777923))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4260167)) (leaf 18144022437905)) (.fork (leaf 18143888236565) (leaf 1183547452611514839356069363806)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 4292891)) (leaf 4358525)) (.fork (leaf 4571549) (leaf 4243813))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 33538661785629)) (leaf 35737416605713)) (.fork (leaf 635) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 66524279136309)) (leaf 58006419)) (.fork (leaf 575) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261243017)) (leaf 4456945)) (.fork (leaf 4424105) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 1049843277800703140339202981928)) (leaf 4210959)) (.fork (leaf 4522497) (leaf 55417431))) (.fork (.fork (leaf 136901614280873) (leaf 172)) (.fork (leaf 139100905971885) (leaf 1188499817268455151218130681952))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4260143)) (leaf 121509793849421)) (.fork (leaf 124802288099427) (leaf 4358465))) (.fork (.fork (.fork (leaf 4227393) (leaf 29139004465157)) (leaf 69823350956087)) (.fork (leaf 4211023) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 30239724216359)) (leaf 4342043)) (.fork (leaf 4235779) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 4456849)) (leaf 4555191)) (.fork (leaf 940910596906454227163330347068) (leaf 4391293))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 4440571)) (leaf 136904298930377)) (.fork (leaf 44) (leaf 747768376060085868192602603534))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 140200551833759)) (leaf 4301323)) (.fork (leaf 4432411) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 4473303)) (leaf 4391251)) (.fork (leaf 58384693) (leaf 56335047))) (.fork (.fork (leaf 4325683) (leaf 141304358969537)) (.fork (leaf 29140078370853) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 47830836387863)) (leaf 4497955)) (.fork (leaf 56548065) (leaf 681))) (.fork (.fork (.fork (leaf 54139323) (leaf 4366867)) (leaf 95115071070253)) (.fork (leaf 631) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 42334217674757)) (leaf 46843117578)) (.fork (leaf 117111747322053) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4407775) (leaf 931005867666333557036501762104)) (leaf 4325655)) (.fork (leaf 665) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 443375084243)) (leaf 119307280490633)) (.fork (leaf 141304358985951) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 137997098901595)) (leaf 4440493)) (.fork (leaf 4210975) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 112706183602251)) (leaf 445254361817)) (.fork (leaf 53823291506) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 138003407790235) (leaf 68725718491165)) (.fork (leaf 767577834835439090877182820374) (leaf 67627683438643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4588003)) (leaf 95111849811981)) (.fork (leaf 623) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 470893077275) (leaf 69827109511223)) (leaf 4210991)) (.fork (leaf 58399683) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 445120127705)) (leaf 629)) (.fork (leaf 4407767) (leaf 4522489))) (.fork (.fork (.fork (leaf 122) (leaf 4227381)) (leaf 673482905652448238364382052360)) (.fork (leaf 1129071441495703231432567619656) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4374835)) (leaf 693292364427837485998026178568)) (.fork (leaf 64328477483107) (leaf 4571545))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 4489631)) (leaf 4227357)) (.fork (leaf 4555201) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 48934106112023)) (leaf 861672762837928402911926845468)) (.fork (leaf 906244044492249402425136169038) (leaf 84122371432583))) (.fork (.fork (leaf 4440533) (leaf 117110136316053)) (.fork (leaf 58186665) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 26)) (leaf 132505178546321)) (.fork (leaf 4292909) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4555261)) (leaf 123709890928845)) (.fork (leaf 123709622509721) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 141304224686305)) (leaf 4522491)) (.fork (leaf 112713566101581) (leaf 466194883345))) (.fork (.fork (.fork (leaf 48453926946) (leaf 871577492225609516479219892256)) (leaf 57269049)) (.fork (leaf 100615985488007) (leaf 140202699579599))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 55630449)) (leaf 53331750412361)) (.fork (leaf 136905641205941) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 42145980485) (leaf 118207768879239)) (leaf 53582199)) (.fork (leaf 935920755438411884356153589818) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 137996964618331)) (leaf 136905372803301)) (.fork (leaf 132503030833297) (leaf 4260119))) (.fork (.fork (leaf 70926889525313) (leaf 4309291)) (.fork (leaf 812149115899509316028228730888) (leaf 673482904471784551806394269704))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4243717)) (leaf 965653078595662189055595044870)) (.fork (leaf 461496689413) (leaf 4555199))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 140203907735783)) (leaf 871577492225609516479488393296)) (.fork (leaf 112711552868493) (leaf 683387635040034771392100712452)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4571575)) (leaf 141304224555201)) (.fork (leaf 44535523123217) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4391269) (leaf 55531042086981)) (leaf 136904835915977)) (.fork (leaf 72019286728707) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4325753)) (leaf 106114751766673)) (.fork (leaf 1049843277800734667185862017064) (leaf 478410187567))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 56515293)) (leaf 54680061)) (.fork (leaf 91818818592899) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 53332287234073)) (leaf 990414901474535384244131266576)) (.fork (leaf 137997098901619) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 67626206978075) (leaf 18143888220177)) (.fork (leaf 645) (leaf 441898509007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 990405230067978467210733617168)) (leaf 464718308107)) (.fork (leaf 54663675) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 4424189) (leaf 4260135)) (leaf 452368769771)) (.fork (leaf 1228113899115946189564484649072) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 53328528744465)) (leaf 4276521)) (.fork (leaf 53332689936415) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 70926889590881)) (leaf 110510650499207)) (.fork (leaf 65426780905495) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 1257824460501553204927940493436)) (leaf 45501833335)) (.fork (leaf 457201197817) (leaf 42414448713))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 34637770743847)) (leaf 455590388467)) (.fork (leaf 48856629288) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 46734412161093)) (leaf 58383297)) (.fork (leaf 128106594902153) (leaf 4260217))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 57731139264581)) (.fork (leaf 66526426767385) (leaf 141303956250849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 109411541508227)) (leaf 98416693764227)) (.fork (leaf 851768033450251791294590943256) (leaf 4473289))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4588033)) (leaf 132506789159081)) (.fork (leaf 70927023611969) (leaf 17044242358287)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 70927023808609)) (leaf 67627683438675)) (.fork (leaf 69823216672815) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 56924943)) (leaf 476799378221)) (.fork (leaf 1104319288879598739917588643902) (leaf 4309289))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 4538849)) (leaf 35737953542169)) (.fork (leaf 4292907) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 51129505521691)) (leaf 14844816416771)) (.fork (leaf 4506001) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 121510330736797)) (leaf 56892171)) (.fork (leaf 4325697) (leaf 57252663))) (.fork (.fork (leaf 31339772813353) (leaf 5021748)) (.fork (leaf 136905372803303) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 119311441764563)) (leaf 58384717)) (.fork (leaf 47834058006599) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 42817151055) (leaf 66524279119897)) (leaf 4456943)) (.fork (leaf 4538777) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 461630923525)) (leaf 51944013910)) (.fork (leaf 4374789) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 4342099) (leaf 473711993635)) (leaf 4260225)) (.fork (leaf 68727329169461) (leaf 132504104607917))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 438945358537)) (leaf 4440573)) (.fork (leaf 4530727) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 112713163448397)) (leaf 106114751766697)) (.fork (leaf 130) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 72018481422339)) (leaf 653)) (.fork (leaf 136904298930329) (leaf 4555189))) (.fork (.fork (leaf 44964896879) (leaf 4325717)) (.fork (leaf 54303183) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 136904835670185)) (leaf 57088803)) (.fork (leaf 444985893593) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 54696447) (leaf 4374849)) (leaf 53331750412365)) (.fork (leaf 99517816021045) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 577)) (leaf 4473241)) (.fork (leaf 4211071) (leaf 817101480593356630685620125706))) (.fork (.fork (.fork (leaf 4538769) (leaf 140204577906811)) (leaf 440690401997)) (.fork (leaf 55401045) (leaf 100615985504407))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4292989)) (leaf 136904835801289)) (.fork (leaf 140204578660475) (leaf 55990941))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 1188490447982663666200514658400)) (leaf 97318390243373)) (.fork (leaf 136905372803273) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 26940249612303) (leaf 68726792429613)) (leaf 1049843277800734667185996464168)) (.fork (leaf 1158785629363652716749034520660) (leaf 787387293610801321311109300254))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 698225385127853240133640929290)) (.fork (leaf 138005018599603) (leaf 78624276406403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0c59f4bdb805a2cfa5ecc995167d2f5e3408b3e97ab0ccc59f4bd38fe22cfa5e8c4dd167d2f3e0c18b3e979b0a3459f4bcb967e1d745a04bc9967e10c45a04bc7967e039c5a04bc5967e14445a04bc3967e07045a04bc1967e0dc45a04bbf967e005c5a04bbd967e26845a04bbb967e1a3c5a04bb9967e0cfc5a04bb7967e1c242ed4bb5967e0f942ed4bb391d22cfa5d8c5e7167d2ebe1458b3e975b1abc5a04bab873e2d025d4c05116812e9e4b08b40974b195c5a04ba3861a2d025d0cb41006609ea51eca3d16812e7e5a0868704f52e7648f8b409737187c5a04b99859a2d025cbc79516812e562378b40972704845a04b9190b62d025c7c55316812e360f78b4097170e745a04b89967e1a4c5a04b87967e0d0c5a04b858ffa2d025c1cb4109d22cfa5c0cb4104ba2cfa5bfcb410e5a2cfa5becb3f080a2d025bdcb410c522cfa5bccb4105ba2cfa5bbcb4112d62cfa5bacb4104aa09ea5b9cb410e3e09ea50aca1516812dc65a08265167d2dbe2088b4096db032c5a04b6b92762d025b4c63516812d9e1768b4096cb1e9c5a04b638cda074a5b0cb3f1682181c20284e9055a1c8433a4b5f8c36136429986fb046e21040a887ef10d20fc40414b5d8f1e0a225acc01516b70d6425f4b35966a2cc44c580370a860ae4163824502f219dc59c4ae990a618cc2778b5515d215742008b5b1662262c59a8ae915ce09140bc8b530cee0c0c59c840f058e0d2c2a1843f04b2049c5ac4b5b85720e2c52382c696b312d40f44b55906a2b9c5aa4b57906a2d5644a81e896a72cc44c58a6514c209140bc8677166d2d462cb855d0802291c01b838b04b20b1c0938ae5096a07a25a7c8bf0b9209b25a6cb31131609140bc867716792d2e3108b4983e62d1e5a38b49139225f25a4ca7f1502121c49e85f506121ba25a3c9cb12f92d1615c838b08012d0e2e889ed04d12cfe4768b3e968317bc59fc6fd07b92cf65888b1516770fb452e87129673297c5318b3787da2c3c3894b3592262cce4558b3193160c9a597c32b0a012cb60be8500965722b42804b298b661402593c2470a012c96386850096470fac2804b218076140258fc94d0a012c763228500963708542804b198a02238c0d34b178a0209fc0d34b158a0210940d34b138a0220740d34b118a0206b40d34b0f8a020d8c0d34b0d8a020ffc3a34b0b8a0202ec3a34b098a0224a43a34b078a0218943a34b058ad6176a581c2030bb52c061d485da95ff01842ed4afd92e6176a57dc1ed0e8d2be61ca874695ef011c3a34af592aa1d1a579c64b0e8d2bc63de874695df12843a34aed8eae1d1a575c69f0e8d2ba63a3880d08412b9e3a3826b08412b963a3873d08412b8e3a387ab08412b8628081c701b12b7e280837501b12b76280801b01b12b6e28089a901b12b663a3875306bd2b5e3a3842d06bd2b563a3882306bd2b4e48285da95a30b5c2ed4acf8f3e176a566c4770bb52b2e09485da9593218c2ed4ac78abe176a562c38d0bb52b0e2ed803904f52b062ed864304f52afe2ed87b504f52af62ed849504f52aee2ed814704f52ae62ed887904f52ade2ed857f04f52ad62ed807b04f52ace25980d89563103406c4aaf81b20ba440b4aad81b2120440b4aab81b2081440b4aa981b2018c40b4aa781b225d440b4aa581b21d641af4aa381b210bc1af4aa18d12176a54fc3370bb52a763fa85da95370d7c27080d895330d7c0c480d8952f03bc1af4a95905e0d7a549c51906bd2a460e4835e951f0ddc1af4a8d803a0d7a545c9ab06bd2a2634a835e950f0d141af4a858ffe0d7a541c35f00ba0002540c35f0cc6000253fc35f0632000253ec465034d29ee2a681a694f301040d34a7792a6069a53ac301034d29ce14281a694e31d440d34a6f8856069a536c1a7137e1402535c1a70d4a1402534c357034d299e0d388d70a0129960d382710a01298e0d384190a0129860d389470a01297e0d382f70a0129760d387b30a01296e0d387c7084129660d384af0841295e0d38893084129561ea827a94a7026413d4a5191fe09ea527c5cf08412936133842094971ce42104a49884215c43a34a47884208ec3a34a45834e04ac40b4a43834e219440b4a41834e158440b4a3f834e07dc40b4a3d933609ea51dc59b04f528e6379827a946f0f4c13d4a358bfa09ea519c2a504f528c63b8827a945f09ec03f85da945b09ec47285da9457178413d4a2984f60a042ed4a2784f61d342ed4a2584f6109c2ed4a2384f603742ed4a2184f6141c2ed4a1f84f606bc2ed4a1d84f600242ed4a1b84f626f42ed4a1984f60d542ed4a1784f603442ed4a1587f609ea509c18f102d28464618816941f172c40b4a0d8e5e205a505c409102d28260608816940f24cc40b4a058c5a205a501c96f102d2806332881693ff0c6c40b49fd902e025c06c49fb902e23f406c49f98bfe205a4fbc81701f603624fac8170a5a03624f9c817004e03624f8c817132203624f7c8170fda03624f6c81709aa03624f5c817090600024f4c817026e00024f3c81710da00024f2c8170ade00024f1c15504f52786443827a93bf162c13d49dd844609ea4edc6dd04f527661e0827a93af0004042881693ab00042f5881693a70de400049d1804200024e7c0010a8a0d7a4e6c1e50001272e00083b706bd2726000807906bd271e00088df06bd) (ReplayFast.packedGroup 6 0x357e6048971151615a259dcad31806202261aca6716a630d41634c2d80e22dfc3ef4b31962e2c4c1228b31185a2cea6aecbf502361d943eb4c9581ca32526adcc8f1049356623a836e9aaf310c40a4d558f8a31826a9c41d178623626a8cbfd0f8a352a6a6cc03173e35326a7c7890bc6044a6a6c831172a15ca6a5cbb5102a310c5a74c6f98de079a6a4c8850ea9351e28b8c689a8b09143064d4383021f9446d4d4195a6173409c88089a7f0b844dc8aea95d305c44864caf86b2204a5aec303169a081c0b682a9005616e442b8b5d0e2e2ba46574b45961e2c541f68b45058d34f64e48ccc9a770eb437682ee9907320c4094d39850e34a44b88d07998a1f52685cc0315a625a46838d0a9a6f104c2464d3599020032699c45518561742698cb5b136534be01485e512e134266018ad3096e10d46844d2d8af609f267fc18119fd32664298b190aba32642004cb5882632d41a74d2b86f602ca64ccb17193134a65d888690c01326664c8a5d14be1c4c1638c2d19870e2c12282b89933330c64c4d2790d23292692cbab1381321664289249a47116c1f385af0fce2cea690c7a11205347e35b822c9a3b1bec07e4d1b8576002c5344d19906a13ba68bcad31806202268acc131381344e27581b49a2312943aa4d0f984a1c1a686c5a50ee6087265eccbd10a5342e4b484c49a131314683cc630b993416412875b09f1340e05683ed16621832680c6df179933fe161805e99fb152c1ac80b899f7116c3898cf98fce0f9a59ec4cf048a0ae4346838b08b60b1c1f385af0fce2cf2670cc310b2e10fc1a58633081e13bc181883519c21bba66ccc1319b1323e2878c8e991b06746464c8b90e2322a59acb35003d2d2e11f8b4a969b2d341314c91992212d267bc62f06b2083259bc4cf166d336e66d884a99eb24ac4cf82c698db31b436d854f15060a22679c00308ea1a9a678c2890a9e1b6a677cb0716160bfa676cbe5160a2fbc4278c69057a33ae1ac854a99d32f745638601102a339e3ea8ce588ea000a53bcc1d0d0629dc0ee4ce387c20dec1d94ce196262c641f682c710a616bc35b845b133e24aa66fc7ef07e13376260877299b71c4c3f3870a99b3295c52c800499af030c66ac13d06c1334e6088aa498db31b45a54cd186b218ba661ca6316262c5c1f687131986214a59cc4cf07ce16bc3f38b38999f116c59bc3e70b5e1f9c59b4ccd98161afa660c35911f530c661882c71622214c2ae8cc107d9332e159868a9993054404184c1049e112433f4c99963232641634cc789821122637c7850d9132a633f8ca898ef2d2c63b8b4718de1cea662c25f1269330e616855d198316bc200845b0d1932fe35b86ee997b10042ae4c6b98d6234a65dcbe5109d31be6308c6f069d31865da8c6099730dec1534cb780da16aa65ac13f196701b44534b4197fe2d0259fc93912ed2d061e386e5168204b459f4b4d935e2cd614e81611923324412c8037166a2d3415c4ca581621fbc6528840996319fc38b4c9d993a16aa657c67f075632b62d284489957320c3174b5796ae20140224ca9849e020a599c38b166602b2653c8c10f3932962d2889f0892054433f8ca1049e0a1c0414ca389d6199a650c9511796191a64fc73f0f5932760368825027e1d6c27c84129937104c09f806c99332c4c1f68b4590a62cc45a2855c98db31b411f4ad997ca2b4c0fc4aa5954a2b6456f8b0b0361325e5ad820c992b234c649c703019e15dc4c04c91824e214a647c5d5191b25041078c8b8ce60f7c5a54c8982a2020c44f83f110821fba643c4eb035132163c282e499070d644304c8188ea049262fca9f18bd31fe5da81a298fb20940dc875b102131ee53583ba98f313fc5448276940f05bc503823898ef248c271845518eb1c0c412898101ca15dc46980ce98e729fc2434c718aae1c741344c6f847e31b64c08577019e234c635c0e51049310e62189c498d3304c14388691762052a62ec36118ba066a633cc5910c13196059837b06b5318e1b3813d10dd31865ee881498bf18fc0cd4c5d918206fa626cc4d0f35316e5b58a1d13c628f44fd857d00ee03fc0ff876716c531661ac89c498af1e144924c55824a11d42ba4c53839e20cc49886c9098931461bd83e0989f23041b34c4d924a1e144dd4c4b89d61432624c2e5188f1e140f34c458d9221bc49888c110660d9c0e78bc10b99310e1ac801498830dbc23a800c987f271461ec359136530ee491855698732d242718455032d2d2e0cb884703162d2a61bc3ed058e2cc461ac2b9071530ce61687129863091415c838b080215744294c2f88b616bc1f64c2d931619da598cb3102f12cce59980a898571fdc5a54b49816e2d225a3c85f168d30a60528908984f181c1564c258eee113a611c1031085308629c81de983f0e1c0184c1d93321a1260dc3350fe5306626f8184982f22e42de4c1584a61c62609c3f70169304648e861c981f0b2c3c94c0d88da047a605c39b009530264ac864e980f0c1c3e04c05894e055a601c8890b19300611386e297ff0f140444bfd81d620a25fdc51303852fe64d2869097ef0d043fd4bf5917e17225f9c25b0e552fc62728b3e97df063459f4bed8b862cfa5f5c257167d2fa63928b3e97cf19b436c4be5967e0f6c2ed4be3967e02842ed4ad395a62cfa5f0c535167d2f7e0ed8b3e97bb)) (q (ReplayFast.packedGroup 6 0x126c63d4eff920e18ea77ec90705e53bee284822517993be62848783158938d628486b51c692ac628484ed15613bde28488b69deb0dec2c08b1a9de70dec1888e349de30dec3b18dfc9ddf0dec0e64eed86f6061a775c37b01bd3ba61bd88c49dcf0dec2424dc98c260afc6e44dd18c260d1c6e84ee58c2608cc4fc4ee38c261e044e64ee18c260cea76fc6130c313b7630983bc9db7184c26d4ed98c261d0a76bc61309513b56309852694d316141b28a689da7161400c8b849da316142d089f89d9f161410c8c7a9d9b16144358d7c9d97161441b8b629d9316144d14ec78b0a1d2a762c58504e53b0e2c286589d83161409a4ebf8e760fe42394d778e76248c5a34c73927a18e46bb8c729d7b1e1443d8b1a9d771e140098aea9d731e144758bcc9d6f1e142a38ac49d6b1e141308ab09d671e142144eb18f0a0642757c7850c913ab61248dc89d571eec63d4ea990fe31ea753c14d18f53a9636a8c7a9d471aac63d4ea181c229a274fc1c517093a764d38b849d370bec5c24e99842e28aa74bc3b914553a562498a2a9d2704c46be4e9188fa35f2747c7a31af93a362b38d7c9d1715f46be4e89913627e2743c16913f13a1625d89f89d071dac5b14e818a462d8a73fc07716c539f60a48b1a9cf70bf458d4e79892e2c6a73bc0af022d39d64138aea9ce70f0c5e64e71909a2b12737c9671c6939b60c98ab09cd723245584e69852637f2733c7f9125539960e888ca9cc71fbc0584e61820e0ce272fc73f05e12d2e4c08b4a9cbb2fd43178407002a13da59bcd75166d342660e8d089b1330746c44d2f981234ba690cbf91a4136b65d38dac9a9f2fe46a74a0797ea281a72dcc1d12fd34a65fc8d289a4b304c6924e599826001272bcc2312c9395661186b29ca7308c32d4e5198460e82727cc2903f1393660e806a9c9730741904c0d981a0ad2724cc0d0ef5391e5fc89189c8b2fd427b4e4397ea2342720cbf50ba538fe5fa880e9c7b2dc439b4e3b981e01ca71ccc17045d38de60b816297ff2ffc08e4e3593fa1f2a719cbf50fad38c65ff88589c5f2ffc2a84e2d97f21e22715cc27099538a660984989c4f2f8c0e74e25984e1d12711cc130f713886609814a9c3f304c17f4e1d983a19c270dcc1d0fb538665fc83d89c2f2fe404e4e15983a1312709cc1d12fd384660a883c9c1f30541be4e0d982a14a2705cc1503a9382660483a69c0f30244b84e0598120802701cc0900bd38065fc86009bff30242b44dfd939e10da6fdcc27130d37e65ff81589bef309c2ec4df5984e03526f9cc1d132d37c65fc81129bdf2fe41604ded983a07726f5cc1d0a6d37a660e83849bcf304c0d54de5984e0c926f1cc270ce9378660483d69bbf30244804ddd983a1a0a6edcc1d005d37665fa82389baf30242d14dd59492202a6e9cbf5114137464fe88009b9f2fd42614dcd97ea169a6e5cbf502dd372653687869b8f30342e04dc5981a1c8a6e1cc090d79370661180529b7f2fd40cd4dab973e36aa6c5cad31b15306e56e8c1b0e3531de6018c769afb28f46be4b5398262d4a6b3cbfd1acd345e5ec8d169a83300c6a04ad998522b62630cbfd18c133be6098cee9943304c6504d53984e354a6decbf91af12d8e5b98b6298f72e8463d4c2d984e30b259ccbf9167136ee609881b170614126aacac91aa933865238ce09b7330241f18199120136de6098a3f14860d445b785049b6b2b4c5ec8d8a9b67308c1874db182a2227c4204daf88ea16b26d6cc13119e110c4e04dab980601a411e85729b532b4431f8a9f169d365664a86db0a9e365261ecc3d1025369e4228a331a99369624f88410d821bea54cc6a113760dec3c288190a8e2b1454c8a170a05368e54c850298e717d463989c912f92ba639f87ad076a2ba26cdc02b05522cc60b68b51840e2d365a680c906962d4415c8b31087e366c2cb4c8f991e20926d0c34b081d32564128c951871367e3348d9d813e2d762998d5b89b2186c6cbcd97077e356a5aac1531b3336645aa8c3116b9366e61883029b3332645aa4d9787322a0c1444b3d8d1a2cf422d4d9595060a226c9c9c912f936465ff82af1115363e5188bfd142a22ec5c685789b1b309c13a4d8b980617326c4c765115200ba5a8c43f16a2214a6abcbfd176a2fd46ab880e9b0f17a41a94c3194ce29945308c309b0b272c4e4866b057608cc4fc4d8397fe222a615cc290ded2d265a4826896872fe411a4d7594922dcc5bf8d7498ef2e7c0828a33041531b654182890a9e1b6c5fc819718da31dc446834e9873065c5568aab08aa30e46158b42991b03946464aa59822207c5524d81953e2c04568863f03360c3c6bfcca7037d35f64fd81fe9af72b6c570879a9af31be45e089029aef25742c84d7590162df40db8b6309a20a7a6b9c9150da628aa6b8c873091e0aec1f482330f52082c0348a09140227e26b7c57b091d35b6247857b0f5135ae3d289769ad31bec4204d67942a0842599cb33058d2ce62338b7d0c2935565fe8d5496ab165c21f834b0192081c0b682a9005616e442b878f0e2e0a2433f8b55089213bc2d28633075530c66188b4518652cf659c8b3c9acb1bb41d64d638a9e08826b0c9810e052cde5248bfd16e6260c0a08915106e1a6c5b18b8310152d4e22d8a3f148629845328b53166e183413c80ad174e06aa64dcc9b0b55) (ReplayFast.packedGroup 6 0x2b8456d8b03153e0bd4626880ea04f08a44468ebf18e5409666f8d690c662cfc1d58d95204732b4654502193b226b45034e399a2a396471c841b06263b646084e399a2a396420d8e38a03f2d0c80ecb5b1ee1406e6658b489913145c43a82871c0a32843c58cd299933cf46998aa716912d465a881bb0d3a33226cbcd97002213d46444b5f96be365a673cce716853f6e79f8fdaa03333d465f50179ad2356c08a8cdea02b2eac7f550138f4207f46d88cdea02317b46f4500f972a37c2806cb931ea5402e7cb808f1ae540265508f8a98e33cfc63850079cc600446d850059e7631c27fecf3f1ff9400e5ef8c78a00334cc79e89ed16913ff65a38ffd1aed3ffe4e5897c9ffb27b46654d9f9ad6367c6b48e631b293fee4a58a550c4e12b47518b7f1eb13fe62e38c7a9fef2eb47c34ff593c23fce5b78e7e9fe322ec5a04d23899e348a7f7cc2f14c630ca7f6cc911e613fae72c8d25083630427f4cc6b19253f9e4a584cf1e1230bc6a2802517463aaa708c78b1c213f9665f8fe39f62299c5328a611cce33d45888b1519b53f8679f89f513e23f6a7efcebf191e2a9c79d4fdd947e29046f686ad1bd53f6e6bb8b47154e332a7ecc9f51a6627c45538f3d16913f5e5418cf09fab2ebc7004fd395063aea7e4cfc9186d3f464f88b4913ea2a0c6588ccb0b1232727e1c9f51aee332c5418c9b19623f0a7e7cc59002a2a7c5a74fcd94ca29847e5cd451a063f265878c329f673ecc6654c73950231ca7e3cf3b168d3f166c38ae89f8716246824fc196062a627dfc45309463ef671f8fbb96b22d0a6a8cbaf15922a846308d510d523ee62ca8f8a9f6f2a845f18b0315322a3c71f4fb597ae34da7d9cf3f154e31c27d8ca6514c2133c6674d39981221a469c4c5393f62f8c6294ce997fa2ed46744c4598062b4c6224faf8b262fd451d8d4d1a761f5a6a5cac917fa352a685cacf183a342a6a8cac917ba35427d6cb9f18060e242b94cff8956302467f4dd596ea1bb40078dd49f57285c37685d712853ea65bb857b0d72197a65dca6b027a245c65d4fa788ea1d246d14fa596ee0334433865e9f472dd448383691ba93e865bb89070ac6197a7cfca17120e23544a14f9d961a142445e80bc9c4f27ec284829b1c4d3e6e1bd88191b453e665bb861300b2197a7cbca170c2610544a14f9596ea161434d8dd49f272ddc2c283a30cbd3e46535878508be32ea7c7cb0d0f0a1c9c05e4f8d8f0a036c6d14f8b93f61e144198e269f132dd40db8dd49f0f2dd40d28dd49f0b2ddc0fd865e9f07285c13789429c7b27944668e3c9f0329ac0878cba9eff29ac15e8cba9efb29ac0558cba9ef729ac3088cba9ef32c342e280bc9eef108c6d14f7593f614847134f7393f61da47134f7193f603d47134f6f93f610f47134d7997f21b9c2518d7898bb2b245fe8bdf153e2ed45fa8653092220fc62e82769a872ed45fe84ab1a8533b653585f319d9343e5848d0e9edb2c2461281749ed730841734f69942a2ff43654f67942a2ff44c149d593aa2fcc1f94ccd948a33327b2ca3f1832139a7b1cc0703d53d8660383929ebf300437f49e797ee279c4104f5d97ee279c0714f5b973e300c3634f59973e300c0344f57973e300c1d84f55942a2ff44c14f53942a2ff42bc4f51973e300c1054f4f973e300c2b94f4d97f614f27a5cc0315a613ca7a4cc01075d3d1e60086c49e8b300c56981949e8730841a44d37976a2ff440a4c7f97fa31fa659cbb517fa236a63ccbfd176a31e25f3cbfd176a09da605cbfd176a13fa62fcad117ea317a56bcad718162b843984c11982227ac4a44ad5980a2b545f34d3d948a34f25aac82503722d542f486a2991b209464681b89b0f20945aa8d869cbf26d41a78e5f19652d2e4da834f1a6e2d2a65bc9b51cbe32da6b0c9b51a6e3582645c9b5019e322a64fc34f193e0ed42634f41869e2d2c06785769997065c66585d09a6734cc0cb4ae995d2065a79fc19705660ce279ec19708aa138a647c2690e7616fc2394b4784d21cec38e8b469987330c1634d1d858e0cf416a4d9d8606127c6ce893900c92cd61818045166a103a6d0c303087e368259fcb3f0605367e6cf82eb060533760a8821d16a233725aecb5d046e0542663c15116a2331a598cb310c0608726adc21d1a3a356a6cdc2890106366c45a81189ac70a243aa8d63191d32c61448cb102313cee01a85d09e730fb405685af0efd336e66d83ec99f302b43898cf90efd35166a280ac969b2d342b6849e9e6f1b0424f4cdf8106337c6cb4d1f90a6347c0f44cbf997e214a79ac85300aa0242799c89503d1324664881e89e63011421f86969a23011441a88049b3336646884a2b8dda160c5154b638dda11045b14f2f8dda0be2796c6ed0f5d2e162bd837317093cae2bd80f716c53ca62bd824a9e4f15ec10d4b1b827a1edc58d4aeb827a142c5754d01827a3402562c13d08ba2b12792c13d13853c8e09e89889e4304f431b4f1f827a16ea78ec475037a2baa78dc475021a2b126fec47511e237f278cc47501e53c5e23a80429e2b11d41fe4f1386b20b2408b4f1186b20db45754bcd86b2021c5e64f0f86b21d3a786c0cd10562e124fcc0cd0fa627e26bec0cd05c635f2785c0cd053e2d8a784c0cd127d3c1e066863c9e0b03341044f03920e14545c24f01920e21f45154c7b920e))) (q (q (ReplayFast.packedGroup 6 0x469e78280a2a34b0d446db8f0b00f9468e60787dd224d3ece7d98c3a944b2e645188b6716e6272c4e38213028a391c6f88f551b1e239c4f388810dae3e848c38a4f1da6289473f51a1a2662cfc63a8c38a33f122c70a519d946a276408d851b1c65423e51a89d9211d295e52b8a5b1da5435e54f84910ca6435c6df519197ae46428cdcf931da5466659e8cbca32f295c52d8b84a32b1d848645191a3223ed28c9cd3723230b3c60550c9969e352c86489baa31f2f347b8518d89222f5c3298d4aa3172d74644c3a5191146268588e12a30f29347aa51859be2391c47389e6a3072e645258f54a3032e3c2788e46a2ff046c4228faea2fb2a845d988ef1f1545ee5cc8d8f09e23bf44588e46a08320c42788b9520823d3a8bccf551c8e37c460f8807182e45de701878b1b3945d65728d1f1cc93fae7f58e3ea2e72e4c5188d8f1ada3eb28b8ca9f05ea2d3a8b7ca9f1bf23fae6ac8bd9001a2cea5bdcc2f004a35126fcc491169d35c643482871abd45b62988a951c053ffe5b78b931b263ffc7f4913314662e7c1a8916d17a632341c488bb1b1e21cc0a08d6f1dae3b647728ec71d961ea466c8d71229228146fc8b4116f629d47f58d1aa2db2e4c5d78fd51686305c5fb864d191a0e2445d8d8f10e6050476b8ec71bf22dec68a516b99e245768ae8d76a2d32a1c70c516793da33c48ac516595420f245828ac5958a3dca8a7cb6f229d3e3e5bb8f8ea2c72c1c5868e72a1f32c0487c512d95421d8443a912c9fd33fa489e516198ea44f28afcc3b22bb3fa479e515b911a31828accc751a65455e6358f40a2ab2dbc8a9c3511cfd45465d881fd1c01453e1a88ecaa29b2c041918db2a2631e44898514b82fe33ea8a4cb8b1f5939f67328e7d15ca347a703c1451cfe3d546028c1f1c0d44fe5b7913ea28f386c1688e1ca28b2cf413c868d19b234546928ba71a062c445995143946240345fd8f3305863bc274dca5714b63a6a8a0c17f186544fe1a88b630bbe2eb468a513d9e7a2d22875cbdd21d544ee7a791398d5a3d4289bc6e71af22d6471f513599e231cc61d8c6b19263cf2639cfff18e544ce63a8fd89fbf33c46354fc59f8a26744fa89f11fbd44c615b8dca9feb00447fa512f9a6a32d2896cc1d0f422ebc629512b946a303c3669126a25336cc60f8ddea24f3434892c7911b95448e4a28ca8a2431e3488fca531f0d447616c8e8aa237122c7254f1b9e363e9e50b8fa6a2331f145f351179a263df288aca531fed444e6518d28a223189c5d1898f1d9d443e4858dd0a21b28c4885c617166d44265cc8f52a20f3e2c4dd510597361c447aa5103812637c2880cacf1b1635040b28d22a1ff2dac27a90fd96c63a4287dcf8b0d5134d65678bd70a5e34d46c550f9828614bc6d950f78bf222bc6f950f5886a3e02879cdf918f934d669a8db2a1e33e2c17250b7a16e36d2877c2df1a8943b61698db2a1d71f146ab50e995b62b7472550e798ce36ca872c9e314663d647ab8b7f16fa04146be8e8d1a36438e52a8eaaa1c336a46bf8db2a1bf3bfc7474ff98b8e278c5bf8b7d1ff23a3a86ecb951e9d436e47c88971a45436647c889720ad435e6218d36999f133c0eb87eb199d43563e28d50a1a71ea47948deea1a329547f34fc999860cbc2958fc8a19f28dc5c98daaa19b1d845508c52a197330c0b2809520c143265e08f8aa18f330c2fd859920c143161478ddaa0fb32b483e8e62a1872d6c7ea50c195fe42fe5f48f90a17b2f0c6c550bb9c4e118a85ccf251b1942de6278f72a16b1e446e950b38c4e29544c790b2a15f42bc66150b397463a8a858cc4b091542be151823120c1429e8538cc2a15b00fc5f78f7ca123424463e50ab9c2a32ec43750a990de2bfc5f48cbaa10b278c84250a7912e23e483050a5919e3492851cb2d1c3542866228e14a13b4274661509f9a26389c5e08d8aa13b0f4425b9060a13727741218dd8a13311c470d5097998a381284ac7911a19424e5eb8d8aa123363c65a508f823638ca846c09502ca0c54831508b99a2370a844c13b1dfe18146f98ddd0bda189c68d508794662e547ac508596da1ca4745508388f23452840ca41147e37b259cc6d104262ce283fc8691b6141f66868457195141ee5b2905ca0f3335c6e1507796ce28364f09044967337345068b38a0eb11fc18a8db2a0e733446ff4dcf96fa39fa6e6cdcd143e373a838c5c720d941be2018bab1d4541b65b289e31d1541ae52a8ea2a0d33d6451b8d051969419e6619061a0c230da832cccb13da31c2831cd031a8a418652e8c32a0bf26746478ebf13da3cea82ec9e3125a3a2a82dca33108a3d5a82cc52b065e415e6198c2ea0ab05146b7904f0f523d62829cc491c0941464ee8a06a01723d4805504f899e14ac1978ccea09b13f46fa504b80223fd2824cb672089411e79f8d051935368e51a811b1ba53be677c8a170a1217746d1504589ea39fa821cf8b137638fa573ce6515ce347a820ce471e521ea281fc5170fba393281eca47168a165a81dcc310b2d40e65ef8c0aa06f2b94648503593e227d46658b48a0672e1c5ec8bd3205e2d54519903187123d42817cd991a0940b65568ef4a05737d46418db2a0533cf46998d77154e23cc5a44aed97ba31361148ac905ea2a7c58c8a831a962d3c3f28a8f1376005475d8c59189a2bb45f34c4d97ea) (ReplayFast.packedGroup 6 0x47bc61d921318d646648fe8c8aa42731cc3739211191635a47318cf118d6324c79e897d233205148b38b490dce483c6b18c6b19263cf44be8b73233228c45cf8cbd1a662e4c4a588451e9e0a547a88b490dce2a8413c8b1517f230c474d8b4514e600945378b330c7e36a45f09209002a23bc5ad8b5d00223ffc71c5211975e2b347f8920ca41f2ebc5b78b5d1b1e45f4646816b23f32f4c8fc520d97b235027f8caa1001a1a646ac8f8b0b2a2d3a8ffcc3119322cfc6b48e6319e231ac8ff8c8aa20b38cc5088f4ea27f305c3158d15174e418a8ffcc3119322cfc6b48e6319e231ac6498f3d187646648f791ff154e128c89e91f318e62b446188c99167e35a47318cf118d6324c79e8c3b23fe47bc8cc84a3154e44f48f98c7308a61b9c54f8e3f002a2d6c89b8c1712fa2dac4f0913f177a2efc5808a98a27f2d0c5d88b5d197a1ca489f8011228a18ac812520599e22e345c98c8d1ac616a468b51f39862326459f897d16d627843688a351fea39fc8228b5f180a26b48128dcb02b61e446de8d5b202e482e3ea84c9212d47fe6188c99167e35a47318cf118d6324c79e8c3b23de459c5a491ff18e61b9c9058c3119322cfc6b48e6319e231ac6498f3d187647fc6398ad1146247bc6188c99167e35a47318cf118d6324c79e9167169230ec8ff8c7323e62ebc6999199129648146188c99167e1b9c5d7897d233205145ec8ff51b1e2d74646917d0c9a05ac5a152059ac621145c98f4f1ea228146148bc9240a28c46188c99167e1b9c5508baf12fa46640a291051862326437391990c8237e400a8b5b168638044ab864d0c56367464690630e423fc2882d025220a3fd483191fb16b9482e8ab8bb517ba2b2473d4fef94be3fba904c6e7175e3dbc7c58d5902d63914903ca8d168548165f0906302fe480e0129056a40323bc8614bc995422c141e491651ee62f2465d51ffa3de30c464c8b3f1ad2398c678919923fa455c56591ef1862326459f8d691cc633c46358c931e7a46648fe9157111a2f745da9167169239ee5508baf17c645947d3804f1df239ec78d91629f4f2ebc7b98f8b19aa05ac6368a9316852b165508baf0b2a22447b78fa7158945965508be3079245947d38f6ea3fb31ac6498d330da230c464c8b3f12fa28d481089e1028a2fe47fa8e7f140e363c5ae8b7d181e090c6468f55204a2f4c60f815b1a7147ee477812f218545be5ec86e722de37e435080151dce2d6c7a491f98c9a2d0a8fbc4391b4547be8f78c3119322cfc6b48e6319e231ac6454aa59376311c3508eeb1c522a9471051f596ce27842fb8e7f0ece3a2a8f5ca39204147be6188c99167e35a473191ef19e231ac6498f3d187635dc4be8b7316ce32f459e907723da40946398a9f0b1e12448f58aa713fa114c89e906d147a3d045648dbf037e313c8fa91f6a3d730c464c8b3f1ad2398c6788c6b192625f465e8b3d20ee47ac81251ef9862326459f8d691cc647bc8fc8d23129633c46358c931e7a30ec6bb897d20ee47b48128c73153e163c24891fb154e27f4229913d20da3d045648c5d1b7e418c00a8b9d18b247f45eb852f18f147f66b1902920e230bc5198dab186547ee6b48e631e7a30ec4be91ed18e6163c54f894b22ce34cc5a48da71ac62b346fc89bb22fa3fd45ae51f98d1a32f28fbcd63172a40a48388e9b168947d65648bd71a8147ce3468cbca3e32f5c63c506d99e231ac6498aa7227a2a7c5b389e1028a363c73f8c8d0ece41b44798e451ac606fc5668bcf0b52313c59d51eb9ad2398c79e8c3b12fa47b4639858f153e252c8b38d331692369c6b18acd1bf226ec8be8ff516b947b65b386d113ba28d48f651ef9862326459f8d691cc62f945888b0519e231ac6498f3d187635dc4be89e116ce47bc6398a9f233218fc568894b20ee40942c791eb08a6317c00a8c4b153233445db8e7505861c548eb8dc2a3df2d9c4f08a3523321b448f6ce7f233a26b46998dd9154e17dc89e51eb9e7a163c54f8b0517ca459c6998b491b4e0f246b18acd1bf247a64dd8a99178e3e2a8f0cb8d23c1479e2ad8db2a1b3299453090d8958b2f8c5d78aa11589479621a90bea19b2ebc86651e38ec23dca8f0c8bb1acd477e78480a2a3bb08ac14a901aa3b710e41e5901aa3b334a46d851d7980a39fa8eac7650dd63b428e9cbb102361de48e98e1702ce3cdc0d984331ba1474e5fb89571ba210cc79b4ce997622fe40fe8ce895d3361c5745131946a44c28e7ca35155a2aac6b486330756303c8d18a07239e4712893ca35181e132489351d18eca473e375901aa00b03c40469004a39b1aec56a51cb8eda36da8e4cb9d238f37c44738e46a38b2c5c5898d23238735ac6888b19197e291c67a5139871244e47d651c1975a39626b6d1730d5a28c41c48d8f1ada3d4267cca671fc633e48ba8d1ca34b2dbc8d251bf99a6387a8decc171ad20eac19485251e6e36c48ddc9571762385a8dccaa10ec2430e5d790c31ee146de6588588a36b30ec8d889f113da341459f8c9b155a332a8d9ca311ea93ce67a88f091f1133e62678a6514c233e45878f38a36346c459f89f51a0a326c7d951b19556327463851af96ce28c45cc8df111623bf430b8f54a35b2c6456f8adb188e3aec0408ca0a35728cc33586c31dba3bfc7d689e69a5f12ac6978cff1fa546a63f08dd91bda)) (q (ReplayFast.packedGroup 6 0x32c42c491b518e62cfc6828c3919262b7c56d89e1234219ac361897900ce3bfc91b8db124ce25e491b86c31dfa28d42c491eb1b1e352463e910b2409499e65a92671ad22cfc31983ab195a32c42c491b5111a3b5c61c8c9318e62784912902509ea3cac5bc8b7d24d21d945048a05238a33a45fd817721e549a6563888d17ba2ec46b48a47163233d461c8c9324d235ac73291d30fca347a8e9cac7111a2f74319915b19d233948e287d523a549a663e864d02ee456c67287d51685499e6a4922916fa0dac7654e7ba45a357450391ef1a9247146078ca917b239ea932ce631ad22cfc5558b490b12341464d8ccb18723ff46b08e631ad216248da8c7316ce27848ce897906d63b2a931ca3913c22dcc4e4866b0d8625e47cb836b1d962e045298f00a4c346e450ccc1703fa3dae8d28db09ebf13d45228a3f13c23b0c52984b0a30728d4885525f9c4e118c710525b93c24494686811502b62ebc51f8a431542449c1b5921f1b6221a414388ef1c0a389c205521f93c22dbc5b185df175a3962513ca351ad235ac550922f1a2222a41b58a1b1b6248064349200943727845b78f2b12c612c450d8a27243d3b6e7318633075632b46588589195234147ec89791db632d491b8cad1952398c6d8925d97ba056c694917d02d53b6e4bc86c31dfa056c5d785891fb2324c6c7923718fa36c45e9864d10d2385c8be816aa4af18cc1d58cad196216246828fd91ac22d9c7318d691ad63f8c8ba8633075632b465885891a0a3f947ec8a6714ca29845228a3f13ea278492b8edb0c660eac6b48cad196246846b58e6524ba2784892925b24be2e6451a8b6713c22dcc4e58c0306d63b2c7958e8316c6031441d8141114a258c8c18d8f1eaa12c47af8f8502e6112c5268f6b1e06286433d525f8b26352292dcb9913c228d45b389c71bb226b476581410e1e1b5c92c525d996a49742c9888f1a92496c688525d8c660eac4f08a3516ce35a46568cb1138e46846b58e651bb222a468889ad1d96122438786d724b635245ca91849db732a412184f51e56258c52984b093ab27844e38e331bb204244d689d51db63a028c2d1492309496e92d8cdb1a3a3cd292dcac717ae12dc924800d1b1549666c79184a4af2d9c4f0897906d63b2a92ac32f0a56346a929c875243b1e84709521997b22b6c60788a91cf64712693ce631b6232b46938ca89cf71e846855225958e22345ee8b1924921f5469452058c9a2f647318db1176232b4654815b10d2385c0b58c4719493e9e28d8b9f1476281c719851d142248fc6a65251a4a23e9c4be920518e625f46788fe91b2a44cc59f92251cf631ac6494e7b97b2365459f897d1a6639ec8fe8bd9154228d44f0921923de281c8128c0f039604240ad901724362dbc90e4e7ba2ae2ed44468ac71cf548966b1922322ae4894918525199e248f2927c40b1c0633fc926c0291ce9492e4548dd2a49333946a18c7900523c72923d2370282363a922cb3b248700344d98ce51a8631e40148f10a21713d44f08a5322154906678923ca1772a845d788ef217631a291fc13b05de3e5c515523d98d6322a91dcaa1243948e64bc92371a522d7291bc9e100222dbc7655125946a042489252359a52341e6838e04a467350c5ab5231a26648c44f086c312f23bfc7658b7d24523612918d22d1a6631ac649522f8f4246e2916c439211d48ae78d8f6ea45328d4422922788723d3a912c88d17ba2a8427a801116be2d7447790c2a44747ac6998c6b192547ae5c98a35108a10e47a78d3b211d48869108b93146a211421c91eb1a763d3a910cd3318d6324a90fc9e116e63a0c5298f00a43b2d745af9200a437056c5508baf13c23a0c5b18efd0bbe363c646864d16861f540b58cc522fa3e2c5ae830b1c0a370c60b8c1f1a2a2dfc7aa5219946a1b0c4bc8efd1d962df49078f5502b6185c81251fd97b22a8427a8011204a2d745af815b24013e9e678915ea40b48148f98cf122ba31cc6788fa718d6324a7d3cd3316ce27848ce897906d63b2a5a2c9e116e6272414c90210d863e7c7804e9b89ea2d8a902ccf118d6322a875ce211c52167466951f399e2457a8ccc2991d9547fe3548c5919ca458c75e8b051d6e3dde50b8f7698631b444f18e8b100637628f7c9dd0486281a909d21323de30c464c8b3f1ad2398c8ff8cf118d6324c79e8c3b233247cc63984530dce2a7c58a90eb242647bc6188c99167e35a473191ff19e231ac6498f3d187646648f98c7315a235a47318cf118d6324c22986e7153e25f4553913d16d628f48cc827916e638fc89b81bf182e313c9028e9b168a171c7d38bbd177e2c0454c4fa79f7e2ec45ae80111a4943ae7a08bb517ba2b248758fbf1c7e1f945e292178d423f0469f51f399262a9c89e84a323e6322a909cc3119322cfc6b48e6323fe33c46358c931e7a30ec58a91ef22ce2d245f18aa12426455c5da8bdd111a485c6188c99167e35a47318cf118d6322c6188c99167e35a47318cf12426455c5658a3523de30c464c8b3f1ad2398c8ff8cf118d6324c79e921322ae22345ee8bb522ce2d245508baf17c634cc8cc894b1f4e013c78d87d5001a2d0c906864d1ac647f4646521798e62b246a88fa70fca3edc0278ef91ce94856084846b1ba547f621c9148a42730c464c8b3f1ad2398c8ff8cf118d6324c79e91671692) (ReplayFast.packedGroup 6 0xa4454e8acd096e427c5e48b0524d9497e6a48a3324de2c1417a91e9159232d4885921f195236c41488bb317de0a1c1d2925ea4e72cfc5558b491a0a326c6658ffd24e618cc1d58cad1cc635a459f8c3919621624682926f15ba2b6c6268acd15a618cc1d58cad1cc635a459f8c3919621624682926f16322a7c85880f10c660eac6568e631ad22cfc61c8d0524de2d9c6498adf15ba2e649358a0522f618fc6548d4f18fa473c9388e10a16345e465a4c4da38a31345668b67173249ac5028ca91a9e034c60b90b0989b32d45eb8c4ca4e735246d3926905dd42c68e790b11cb545e68bc9225151e38fa938ccc10029487e008921ea3d32a745f191e9239d49be114858f196a49ac654526d97963df28d7c15d15a246ba8e9ca3f1482398c4f08cad159a474c6548e9b11ee0f8c1558deb234a30a46d88bb3179149ae518910aa3a7163c5668a9d17c637e41e48b0523d143ce750862721c533a66df924d802a312c62c8c7f0302493274dcb6713c23a6a52bc2ef1e5a363c52b4a0596ce27842da836b16c5384660b898d1e6e215470851af94662e545cf8e631ad235ac8d791731952295c8438c29088a33e4860837f23cd42065b389e1181e124465484f511ee3c2c0519080a4d32d9c4f0836b16c548965eb8ad3176a1a8400a8fc118b234fc3f28d36a4b7496c6864dc597e60ac4686853f051e431446386271b8a04cc66d51af91ee46ba902d20519e248f2671cb95146e3d4a6b6cbcb1f153e3e6888c6320314816928920519e244cc7c7920519e23fa49288d9522662cfc90992471ada455a7c7d02515a23c8a7dccc59002a473a7b6c30b1c093d1e197852b19b5431629f90c49e4733c47f48a9d0dce36548998b3f1e46358c7a38baf153a1b9c7b68fb9177e2b127b6c59520853d1e8e78fff9fd22ebc4dd8f8b183200545ad8be311de013c5ae8fff22ae2ed454c4f23975e1b9c5ec8f2317b22ebc54e86e71f7216548214f23a39e1a8400a81bf1dce2d6c62791f91e922cea7dccbaf153a1b9c5468b431f7205aa790ca8f15222a342488baf153a2f8c3738b4324121f540b5831f06160f246628f1f1e423c8c6e18e051e8e11fc4b68f6d1c5e3e3c75c8b071d793db65788f6ca3072ebc3738bd90922473c3508015037e3b9c5ad8c4f23f23d2459d5247953a2f8c3738bb515922f7456292091bf2013c54c4d6d953a1b9c6cf8cf11b2a35b45d78a9d159a45ba6b6cd631ada12447228a9124322f0c5e990bb191a491c5ae5219892228c46048a9d0dce482491d8c1900222dbc90d501d975e495c3b0901c9adb2e4c5d786a1137600547c58b5b23f232346c78d6d028248dc5ae80ed0116318c77a524597ae491273dcac9190e31649278015152236fa631cae516ad463654e918ca40b45ac9028d9519e249446318fe9153a2f8c5668e7b1fd244cc51892672216409273dd15704522f5c73d917898c7358c418902918d6324a8e7ca9f169d45de0bb8bd1232539ee0bb8a8f1cf638fa933d26714622b342c78b99153a2d9c59f84911bf226ec00a917d19a22d7491b81410e1e3d546a78c1f182e1fa48bb520596ce36546789133167e27849288fe917c62a74902902509ea3b2c244870f2336358c56691cf1462442a8e7d157045245e40bb8a8f191a38fc5c789bb1be245f43b68b5ca2f32f5c5da8acd1f6a352c62c88911eee39c2902ccf11fd22d9c6ca913313c2481454e918d22f2455a902cd6323360bbc1b58b62a337369c63a8d3294af2d9c5b989cb05de12247968a57230e466a8bcca3124ce2b342c78a9d16ce2cfc5cc84911bf226ec00a917d19a22d7491b81410e1e45e2933cd3318d6324a8c6cacd0b1e2f5c8c68df902ee39ee35081bf1dce313c7a48b3aa4a325f49288633075632b46588e7b24ce398c6b48633075632b46588589236a31cc76d8a3513e2398c6b48b3f0c660eac6568cb10b12341464d91a116d6278c4fd9205048613d476589791bb2476c3758d49238a473c4b48acf18c5481651a89f11cc635a459f8633075632b465885891a0a326c5708adf15ba2b6c8d08b6b13c627ec654815b240a476c3758d49238a2f6490c87a1230625e48928dcb1a1a2fcc08a89851c92338c7095205946a43f2933c5891a0a27b46b08d329cf7459c928516592d21ec4631d0e918c636d28c1d237230636c4889d11308c5496e08a8e48a30748dc7658db1180a21a46504edb9ad218cc1d58cad196216248da8c731a0a326c4fd8ffd146a17dc87e509b89ea426c7958066a4af056c3d08dbca1fb2dac4f190fd1bb225e476587671d9949967658140a1fb2dac4f181cb135a43f2928c97d24a2398c6b48633075632b46588589236a31cc9328fd91a0a358431983ab195a3f444fa8e631ad232c42c48d051936332c92b8d7723423b6c12189e1146a35a46b58fe51fc645d42c48d051fb229845328a67230632d47af89791bb222345ee8e6524b62ed45d78ac722ca336c68e8f34a4b7352425692611a213b6e4fa8633075632b465885891a0a326c6658fd124ae35dc76d83ab195a32a492d8e62a4cb49447318d690c660eac6568cb10b122cfc5558b491a0a326c66592651cc635a459f8633075632b465885891a0a2c4c6918c391ac2398c6b48b3f15b618cc1d58cad196216248da8c7313c2468451a8e7b1cc635a431983ab195a)))) (q (q (q (ReplayFast.packedGroup 6 0x28c45c988451e9d381e92891a119e218cc1d58cad196216248da89e124b21b446398a351c0e18cc1d58cad196216249289205234233c492c815b24ba3f4459f8adb15be30e46498d0524e632d45ee8ff52225381e654824309ea47bc73f8b6b1c0e32765a48c9d1995381e4f084f5083e2aac59f8a3f148a294c2584c4995ea3702889cc091cc636c48898d26994b43f480d527382b6302473181451b1e3fd463e8db11a4e2f4c3268bb110d2470623192019946385a92ec15b234233c47318633075632b4658858904f22aac59f8a43147e3f646828c9324ba2a840a28d8f1fea31f46d88bd32401497665a925d1b6200445b791c0a44b31f46495205a4a246846788e630c660eac6568cb10b12496476d920524b2494476d91a119e218cc1d58cad196216244a58aab15b62b846828c9b1ffa41dc654922524e6124454f858f16ce27845668df91376315c73f8c0516021e6a912c633075632b492891a119e2496483b8ca909222a7c65885890b1e2d9c6828c9b1872324c58c8b1315be2b6c5558e6312964894656907719522d9c4f0821314622e647fa8df1182e32946248e06a44b32d49128ac91a922e545198da71f5a36ac6658c7d18662d248bb905d20e2421473d8c2f1b620e948e15205967e3f647e88fc31a0a49bc54e90771952481465a8ac91bf226ec8be8ff51b6148162488b67153a27840a28a3117323d547fa8e7f183e36c4602917d13760b949028e44a44b2ed42488a9f0b1e2b4c56692251b7e2a445478fb506b6321c62c840b1eee39c458186551a7e2bb60c08dc2a443102c2c784170a5e493c0a78dc29e4715945f68e1ea4e735244798da720353b6e8d08cf11cc618cc1d58cad196216248da86d118e63b6c9398633075632b44f08aab167e3f0c5b3836b1cfd49ce5a48d0519363ff48ce8ccaa4a335a47318cf1247a49446b48e6324e645ac8b38cf11fd244cc92c8f231fd21b9c0a2920f1bf93c8e8ab8ac9248e3c8c8124dfd93c20dac73f5159908a4562928cd691cc633c491e8d691cc6459c8f98c7319e23fa4939916b2266367c92c86d1242628d49288d631bfa40948f78d3318d6324a6fecbaf12961b440ad8dfd13c2051490792211cfd37f68ab8bdd245e37f421c8d3318d6324a6fecbdd02b6302451a89e1229242d464690170c9a47e40bb87d519ca37f46a18bf31ba622a45ab51c5848637628c6cb7d1e9d42d651a81092169494651a8fe922661b449288bd91812056c7fa923aa4a340948f78d3318d6324a939cd691cc633c491e8d691cc647cc678925924e631cc4a5925122ce33c4899925920ee40947f48d95231a499c8ab5251a336358a939cd691cc633c491e8d691cc633c4368919d1a6631ac649525992fa291c92c927313da34cc31983ab195a32c42c48d051ac141a65fe8b9320d1496692c927313da34cc4f88633075632b4658858924a2459c6828e631ad22cfc56d8add153e471457682f524be32d48128a312215471692889e10c660eac6568cb124e62dac92c89ed1a66324c63591671cc635a44f88b3f1632367c7328f351a3a2c4c2c48d05193627ec8e2892d1e8e2c64373916f204a45e465a8a31221545e65668ad322f13d1e6a491dd1e8e3b3424490e49b8b278427a8fb0a4b349cc31983ab195a32c42c489fb13da34cc928925922ce341464d8ffd1ac227c459f8b191b3e399479a8d1d162618cc1d58cad1962162468291a116d627845b989cb24de37145b589e1011a24b49348e909b8b47146e282f5159a473c625848b12d243a26e2cd4911e6371493482eea4b349cc6b48e6322cd310e6218c7e9e4f35bc7948f27138e2e6492c4c4198822cea8e9cacd153e163c6fc89bb037e313c5808b3b177e3ada6e2ca33172a28f46d590872292336c2e38a6f1d263ea45c252059522370a939c633075632b46588589148e49cc9028fd91a0a3582902d2051cc635a452392730c660eac6568cb10b122cfc61c8d051ac149ce92892051cc635a431983ab195a49cc3738d6b1cca37145308a651fc63f4479a9175153a2ebc68e8cdb07923dbc6ac8da89b8b49cc9028e631ad218cc1d58cad196216249288b3f15b62b7461c8d051b8a2a7c17a8aed196a28c492f910b204937169028e631ad22cfc5558b490c660eac6568cb10b12341464d8ccb163235ac7328f351a3a2c4c61c8ae115be2b7456d925124e61b9c8d091c51b8a48147318d69167e18cc1d58cad196216246828c391632494493986e715a62b348e9925124e628c48b7910b2049474e8bc8cb49b8b352451991dd1e8e416c09d8eff1dc2181454f863f1b8a391435089bb002a31446238b5b23a6398c6048d2708f2431492d51d3a04a0f8c8859089196a2f748de525f8dce1e847098575091635646518e45151a495a8bcca9f22f145be54f8acd15a61b9c8b78df9178e2c0454c4fb1a4ca363a939d2051cc635a431983ab195a32c42c491a124a249cc9028e631ad218cc1d58cad196216248d08d6b1cca49449098a43147e29845328a671fb23f8c7d88fd11f86341479a9175153a347466d925f1cc635a48d08633075632b465891d31a923f7431983ab195a32c47318d69234216248e98d4902ba2a745f18d6b1cca3cd46828fd90b1e2c141e49081235e32d45da8ac9153237e27eecca91d3623dc1f182ab1fb9497e7c7829124be) (ReplayFast.packedGroup 6 0x341c7b688a9159e342250dcd491726487c6d88869050e36f43ea8cc51c0a38248938c1f0d863bf47aa4f6d946a050c7b68a1b1b6221a41439234980f301c08a8dc71a193db660280111b6221a491a4d0782b627843688ff5224a449c6d88d0d10d20a1c69481151a0d34265ec8a6714ca29847328fe322ea3c8479a8d1d10ea1e846848cdaa17b344c85e8f90a0db3fd46d84d2d93c225e41b58ecaa33327845b989c9233127565cf89e116e627245b389d5233319ac36189791f2e46647804d7b915212b46ec49d596ce164c4ea50718f6236ca770c9e11e423f8c1b58e7e9b8f04243c891251b8e3b8433551ab972a019c79491c72356391a6fecf211bfa3f8a68bcb6713c2223c4548f2700ce376292fccf1247a48146788c6b24be345c5198a311ac648cc7a04d17a4be2a7c9028cf11a2e31ac6498f3d16d6114c8d08d6913fa484c838925f240a33c468b8c6b19263cf48d08d69226627f49098d7b24be2a7c9028cf11a2e31ac6498f3d08a644cc9098acd221640942c784911a5a41b47b68d769a5b2b3454f8c6b19263cf422991a12266163c2488df90d4226ec00a81bf1dd633446278c41191a34b46238b6b08a6367c4f08d8f1f6235bc8c59253159a2ab46318a471f1e3af4582916f177e4402696cf6d1aed35ee6b1925d1aee35ec54f8b6b08a630242c784911c8a00545ad8d79182e2d7c00887291a5a09e45d68d149a5b1ca4008858f153e12442298e45002a2d6c6bc8c170946495c5b589e116e634b456892729a5b2e4c51e8d9f1a462acc1158e931d9a35f46969197091234948678ea09af7442c66f50719e822ed4564822920e208a45648bb5153e33c46358c9316d6114c8998d9f13c227f42488dbf0d4226ec00a91131dd6311c5ad8c5919a245dc6468b571ac62e2c1c48d7b19122d7439490df2052128c5ee8d20a0e3337c9198d631c7e46145ee8fbf178a2c0454c5185938e35dc8148b95230948ce1148ac9176a114c580916ea1bf437c7a74d7b9af640a41158bdd246535ee7a7894b0912348c766892d15652d5e2298ac904522ed4580916ea4e7163c54f849108a639148e1911397ca2c1454c51c3977e2f1c7df525d97262dac51e89e116e623cc52b8f271e9e3a4c47a87671d323a0c4a78efd19c53db65ec8fbf178e2c048b74c418b5231028c2ce9b0b0e16d41779184a4a702344968e929e4332fc6884d17a40a33c4553913d18d6324a8b7ca9f15a62a6471f518b89ea00448c59024a4172ef463c525f99e2497c91e4ab3948e3e3a92fd25f0da2481489a8a3519e2468489989e1154e2acc5b58c6b1cfe41147fa9125192630c47dd83cb1ac62f649054ab3a40a33c4553913d18d6324a724c7d502d633146974daf996a2ed44468ac716861f5418f8ce51b5e3c6c6278fb502be0a5c59d8a9715663922905cd5b16ba40945af901702b634a4143920a9a7b2d9c73f525fa4be44d2733ca032305426e4f0909aa4bf4814678925f154e44f46358c929cfb128c09187dd02b61e8492b81150faa328c662848b1c0a0c2c7094d35958e2c040a1852f1a6a31e40b28c5919b6399c73e525fa40a497c51a8cf1234235a44f0921316d643f45018d3d146a43f41e58d6317b21bac6788c6b094644cc6cf815b22de056c51a90fd0796358c5ec86eb16d628f425184cf19e244cc6cf8e9f063e313c5678cf113c2345c2d48c8d06d63ec28b7cf41158e45bc68b8ab31e4221d43d092570faa328c6728cc5091646449298a971ed93c865ec8a4722023e3a69eccdf048613d47858f2b0d6218c403391251a7a294c25851838486278427a8f0b0d6218c47958067224a34f452984b0a2df056c251800d136633945ad8d2124653a7e4f08b73139634846948dbd148e2d743158f8f002235147d88b6317362e9c7c28e9ea4bf28d49028cf1154e47fc7dd8c6b19253eee79e913d0bee35da8ffcaa721fa44f47ef8c92a40b48144be51c593c247127e8ca531d2949664488e0782be3ada8a4ca3322914946563924498832b345e78c41169d42ee8be816b02b642ec5e18d28a40b48149288633075632b46588e0699d312446744e078b12381c59f8c391a0a3582703c5891fb234146b05205a4a2481470392591fa22c645ee8ac9176a1b9c54f8da9002a31646aa87e515263c447e08bc516b62d0a7e8cbdd15922ed43738633075632b459f8fd117c62a745d791ff158a2a4c7dd91cea3ff2ed48ff915aa407418c5cb8f591b56480a7d6c99311663aea92cd20524a218cc1d58cad1962162470391a119e249647d6921324b218cc1d58cad196249449028e070b121b9c8d08cf11cc635ac0a28c09153e124492f858915562cfc7ec8d05192632d48b78acd230545be8b78baf1556124454f86e715022f4c8fc87d51ab2473c7228ab71e4145be6c78c7ca4bf3f4459f8adb15ba2b7c5898c3924be34148b78c9b196a352492e91dd2386444c24886e7002249cc831862b16ae0b0c2db8e030816312c6d451139b62349c8898bb1050e21445e18aa51e2a473c55e8d7aa4bb28c431983ab195a3f4459f8c3919262b7c56d894b2292497463e8c9d17a642148894fad99523eb47e88b3f1872341465a8a3122153eb63738e630b1227840a2863307562aac5d78b3f1fb234146498cb5208a2dbc6c78db118fa47e48be816aa4e7294c1628ff6a4bb)) (q (ReplayFast.packedGroup 6 0x358c5cf8a571b4d43268ab8bb5159237e400a8a991f82013c78887e52191491e8b58baf248e48448ab90bb1ac628c45ae9159172600445b7923724763ec40a08489191a3d445e9864d23f21ab490c922f113a2a448a18d10a4772e4c51891731e9e32342448bd3246e48ea8c6c4f513c2471436189791dfe4634765517f9ad2398c678923d1ad2398c902917f22d625f476f8cdf09ea33c48b392311fd22ebc5508be324863fa451a84f524462f644f086c312f23bf491b8ecb1b1e2d749078c8d22fa2a2454388a307ea1a647178b231e89488e8f78d3318d6324a921d24122ad48c69188d62a4832ed4563920d001a1a6478d804f1f1545fe4be8d691dbe337c27a8e6319e227845b38e9b1d9625e491e897d22ce33c489989cb139246747434edf9ad2398c6788edf240a35a4731916722fe45ac920897d19e23fa40ad8b15248635a4731916722fe45ac9208a3512fa056c6048cf11fd244cc4f092231ac647f45ec923b16de48dc4bc9125140e405c60781cb2435490e8ab8bdd2486358c918922d002248e45ae87d502d622744778ce5188e350c6348bf11a7d3b7e6998c6b1925490e5ee8b15158e490c906517f9ad2398c678917f18d6324a8bfc97d16ce35a4731920519e244cc4f089cf162a34cc28d8c6b191645fc8ce8d630cd61b0c4bc80671dbe3bf47658f290e66460464688a3179e491451a851b18122c5c5cc9109238e391c6f88bfb1b3a3d8c5fb8a0f182e029c3c58dc71c5e356c77b87970dea383a922d157158e4912902c97d0c660eac9099205195a32c492f8e631ad246845568b3f0b1246d450d8c7322ea2a7c6828fd91ac2326c5328c3314ce29844f88d6b13c227f47fa8db121362a7c22985891a0a326c4fe858f09223474248858f12962a7c22985891a0a35846498a25196a2b245ab8f051b7e352461786a1137600545198b951dd6311c62c8cd1191245dc559913918f934767ed88691a39426e654904520922dc47ed86e719b632d45648bdd1f7d336e518910a9a3b39145ac8d78944b12442c78145153e114c2c489fd144a363c63e8e45072e310435089bb002a35247758c4719a2450c0ae8c891a2145d65338a6514c2398c6b48d6b1cca3f8c8ba8f351a3a336c7318d691ad6399479a84530b123414656909b153e114c2c48d05193628fc4f88a431cc627f42c7849120fe3f642c48d0508a6163c2488f05196a2c145f28fe3153e358451f8a431cc635a46b58e450d4226ec00a8eeb188e334490f8db1050e17cc5f78c89154a3c845e391af224e2a6283fcfdb1c8a00545ad921f20fe35e284dcca91fb23584937926b196a18fc7825127959a3522782cb0517ca2a7c5da8ac9153236fa8d7cb05147e290c7318cad243e46bc2f98db09c93495c43a87a11c91286e9028633075632b46588589155a497c7318d69167e34147ec8d61193627c45228a3f234227844fe8a1b1952090c27a8f050c660eac656925f143632a427a8243240a32c42c48aad1cc635a459f8d051fb2358451a8c9b148a28fc4f889e113fa2b4c89384f5048628d47ec8a6714ca29845228a3f1ad235ac73289e116ce49ac8248e9b21363cac65a8fe30bbe223c4b18ac717ae45d479a91cb1e4212c468e8db112d228bc66d85f317de445c6c551279fb6128c5ec91270da2107c82291251b9612c45b88d0d17e628bc7198daea24f2f649028633075632b4658858924be398c6b484a3155a2cfc6828fd914ce29945308d6b1cca27847f191751e6a347466d910b196a2b1c44691271e42493c3ea8ce51a6e1f9468f4f059a9246ac7ed8f05083e294c2584f058946090c51a8fd914ce29945308a3f148235a46b58e6513c20eac7f191751e6a347466d8b051e0a28d48854f05996a22345ee8f05160a28d44f08435143248dc6d88bef22a2225c7c8816a943325e489291a31a1a048c50c8c969e0b3c842568d7b2352493c78285250bf205ac0518db119f2376c2f98c29217d325e6de8c971c2538ce51a910aa49f0eac5a191bd17623daa893cb0517b212dc21a8db50d3226cc7c88b5b17962d0a50dd2050c660eac6568cb10b122ab492f8e631ad22cfc6828fd91ac228d464d89f1148a29048d08d6b13c227f46038a1b196a449c6a491ab1fb6128c5ee8d071fc645d49278e33095a3c82927c4ab24ae21d43d08ca3249d38ce5338a6514c228fc5208d691ad639944f08fe322ea3c8479a8d1d115235ec66d89791e0a48dc0518db11bb630a467651ab973e28d44f08b73138e2d9c5ca8593235638cc6ec89ad0a3a3cac3d48e990a923d3a893d2050c660eac6568cb10b12497c7318d69155a2cfc7ec8d052342286c65a8d611936299453089f11ad627f45eb9127240a2ab492f8e631ad22cfc7ec8633075632b465885891a0a468450d8cb513c235ac69a836b1a7934d65eb8a6514c234d2893cfdb1a0e34d2793c517074a048c7028cf71c25286e4f08a41148a16246828fd91ac2301c51a8c9b13e228fc52189fd143628d44f08b7313fa2d9c5cc8d171a5a3c9c6b48d6b16ce3b844f08d2d224a34340919127217a2d9c4f0836b1cfd42f65678a6714ca29847328fe322ea3cd468e8b0119b612dc21a8e4b091642f43644f279a922e7c2c98a571bb238cc86e8f270a3a152474c4a1b9fb6128c0ad8a1b02b627845208a45180e28fc6b48d6b17b2) (ReplayFast.packedGroup 6 0x493c8c687d507122b2c6728c7d02ee456a928cc9d240a2c5c8bf8b3f0c660eac656897d196216246828c9b234233c473189e11ad6399479a8b150fb249445eb8ac719523504121800d0d3226cc6728b5b18f2307c7d690491fc2128c4468b431b7a2ec460b8f6aa09313d44f08b6720923b2c67c831d079e377a76dca350b12341464d8e6313c228fc4fa8a43075632b476d91ab243e3f846d884a31a2e2914520815b180e21a41438dbd0faa33140a18e049a2f442c6544edb8b12341464d8e631ad60eac6568d491db61f6451a8e6313c2291451f89f5148629046568b671a2e49ac5268ee11a5a32a46d884712346145c1d29125180e0a1c72d8d0d09161c047938a871c693b6e7f08bd91db627845228a3f1482056c6038d071fc63db445481091e4239f46864edb995228d48855139971644e2723cac91c8d32768bf8633075632b49028b17167e32c42c48d051fb232746b04a4d97322d9c4f08011246e2d8c0a085df1eaa293472c4c9da2fe18cc1d58cad240a2c5c59f897d196216244fa89f1193a3b6c54e8d05234233c47ec8b151f86481458b917f167e18cc1d58cad12fa32c42c48d05234233c47318fd924de472c31983ab195a48148bf91a1162e2cfc4be8cf1196216246828fd924de2a745f18e631ad6273c58a8d510c660eac656920522fe468458b8b3f12fa33c465885891a0a3f649378a9d17c62b346fc81bf189e35045808bbf153135466a48d5116ce299c51f89f713ea290c90f91731b6205745d988ef22fa37f47b882e51e1e33ac6444d51996a2b2472351cb99523a6c93585df196a472c5648db111de2c0431f91e89f873f0c37392111a92354431983ab195a290c51f8e63158a42ec90f8db0958b32a4519910a9aa332d45da8ac91aa22b145a787e51f6e34fc3504e47a42e37e4547924ca2e72e545198b9f16ce2dcc50291731c8e471c4f388811dba3bf47d091871d393b6e8bf8633075632b49028b17167e32c42c48d051fb235848bf8633075632b49028b17167e25f4658858913ea27c464e8edb1f862ebc8d88c7317c634148d08cf11cc627847ec8a45147e35ac51a924115423114654824309ea49847af8978a4c335ec9308a352215498665a8bb5111a2f749308f211fc6107c7fa84b11b6228bc4778acb24553116902917f0c660eac58b8b3f12fa46846788e63147e290c90f90bb1b6149065d78be3162e2cfc2c48d051fb246846a48bd91542490451a8e630c660eac6568c45148a28fc0ad8d071fca289a622d10b195149069208cb49db7481458b917f167e18cc1d58cad196216246828fd91ac218cc1d58cad240a2c5c8bf8b3f12fa2fe44f88cb10b1246c463989f5193a468476d8fe5188a481458b917f167e3f6431983ab195a25f465885891a0a35ac8d08cf11a2232d45da8be3158e2f5c5508fff1a8131168d58d489fff2c0478d800c9a2328d45b38e6313c227d46568d1724d634446968ca9224a34344c28fff10ba27c41e88aa10ec2392c5678c449fff46ac6a4517f92fa35a47318cf122fe48f27dfcb0115a22a7c8e18a99177a2f147df517f9ad2398c90291f322fe3ffc6398cf1246631d43738453159a1f647f58ac3157e45ba63acd6314663f4c9238c75230a2dac5c98a330dce114c4f08c09153e1244722801516b635e460b8b5f00221ca491b8f0b028201f47aa8a4d1a2946168858cdea46735a4731920523e645fc7ff8c7308a633c489989fd154e2c548ae8b672466358c5198c6b19263cf489e9185204a4974674924698eb2a9c63a913c9fa71b9c2298b15176a2b245ee8a9f1aae38fc7df87e513762f147e08fd299d32b242c78a9f092233a46df87e5137629247e9525d94664972919cd691cc647cc7ff8c7319e245fc91992051ad245fc73191f31ffe31cc3ec8cf1162a4944923858f16ce278454f8491188232341b58fb0a467337c9198a31221548ce9199246a3372f5c9234fffa2fe35a47318a35154e3ffc9028d691cc633c48cd92471cce45fc8ff915d094644cc58a87d9158e49449068cdf001a0d346c28ce51de62a3c6304fff9ac63ffc89e8fdf1925484e58081430a5e2b2c63c8c8705a643e45928dc0a33735a4731917f146a466c733917f1ad2398c9028cf1242647fc8ae8a351f762f643ec84a3146a35a47318cf12266367c4f09183147a2dac87e86eb1d3e0c7c5ad8c4f1e8a2c9c73787011ab634b48924e9f98122f646de8e9f16be3fd426751839ad2398c553913d1fbe324a7ddccdf1f762dac87e8a032305466e6b18fff1ad2398c7dd515796b639ba733d17f1ad2398c67891ff22ba056c66f8a351f762dac73390fc9fff0f2c87e524798d63d027ddcaa7227a3f7c6494d8589ea27844fe89211ab644944bc8ecb16d636128ffca351ad2398c5538bf923fe3eec7ef8c92a02b100c80a521789222b245da8ce91b7e1f9490b517f9ad2398c678923d12fa48146b48e6322ce33c47f491f322fe31cc54e924719be3ffc6b48e6319e22c5474d82ef22ae28c48855157a2ae08a48bc919b1ac53ffe8b586e72422358c7ff8a3322153ffe8ab8bb515922b147ff91cea48f48146b48e6312fa47cc8bf8c7319e244cc6cf91671fd227849098c090b1e491c24892050b1e459c6788fe9153a2f8c58a90c9240a25f48b38cf11fd244cc58b8a31173231ac6498d3324ce))) (q (q (ReplayFast.packedGroup 6 0x305c77082791932165c5568aab13c232147fe82df025e3cc47578cc6a1733214654862b1ff932165b38e7e992f326468c8f3315a230e464b897d13c2294c1b58b36992f32d41148bdf0fca34dc62c80151b51446e31f8d8712fa3264682858919622f1460b92051dc209e42cb8aad1556446c7988c97190a3abc6638565025e366c83b8cb71ff9325e6c392051932165c88d8f3112fa34142c48cb1178a305c68c8ee104f22ab45558a9f190a3ccc7578cc70aca04bc6cd9077192e3ff464f822917be1f946a54eaf86d62dbc23c8bad1a2932166b5897d1632291c67a8ee104f22c5c58990632106331c6b58b1716262c6464c9205148e33d48318b0112fa34647708ba506d6447c7998c49183e0a1c2c782c319b632146e15069993241a288dcd6b15a234142c48cb1178a2c645238cf5162e2c4c54f8b01223625f46588bc51dc21aec7fa8cc6a237418c542911b137630a44b48c57205e336c5cb8c05189232b460b8ee106ba2c5c58984b9074a2d346638ba720de378c6178623186541a61f78f32a2372b7456d911b150947762c48d0519363b844a58c9518722ab45558c29211a35248ee9068978b18fc6b58bc5163232649028a4719ea34647708d95162e2c4c7998a531d5e307c38a83ef2172418a757d205193234647998ad11d5e2bdc54f924f0b1e380c2058c4b1509493e5e28a491602493c54f8ad113762a12757ceaf240a326468c8f3315a233f45808dc09d5f2c045248ad1178a37042ad8eaf18ae2b5466d50b9974a3e1c79089b72171493e7578c5715aa336a67ec86119a233f285cccc7195133e65ee8be6a1072dbc00890829aff3b8458b8b13115e42cc82b5083974e20e48414e6597be350a67ec58f22e70b0c7014bc5978a2a7c8b98ae115be2b6c31f8b01189230146508cfd0f3531266b58b1716262c645238cf520c62e947708c49183e447a624cd6b160218fc5688b1716262c6464c9205148e33d48318ba5153e34647998ee1187231245688ba51932481468c8f331dc230e41698c871cca447c6cd82c50b12341465a87e5045231fa624cdc115f2447c3c682c51b3616246828cb5045231fc62c801515092f1654f8c99240a34647998adf15b62fb4568863f16022f1431f8ad1153e21446ac8a84978b387c5e08bc7178a3c6c3538c491afe2a128d2ccb5159231e255ac15d15692a167218a85169d2bc66c68af11be93cd683b8ffc98930fbc568863f160231247124e659dc22e943c6911e992f1a740a28a310c2e3d545bf8b7d1f0e28a473f4f218332447a8d5c08d20352ad65748aad155608ac55a525182ba421a55ac2951f8d336e5708adb153e1e6a8b9c4910b1e0a1c8b9518998762ab455590649dc335ac58c8b171626348c5238cf4a2e7481468c8c9920a60b0c799505395be2b6c8298ca0a4df2f6c32e8d8a93ef2bfc72b4a678d4e37d28b7cf0f19d6334c6504fd7987646dc6498f3ca267368465e85969b3f3cc45728c90997f459c6788fe895cf2b1c5eb8f8b0d3235026b5cd6b15ce481465f8d189ad32ba44ce4d6b9ad635a47318d9f1fae44ca90fc9cb12f941e6772866aa3230b0c2559191030241e280cca47203146de6358cb11a9146868db91a09c1338244418e02a343332c6828c9aa237312c88d517997a6323276dc9e316d641128d8cbc5168542a6614914b21523852837ca5520dd452e2678b7b1a8a2c3c8a54c9d9a8a2e9c6178b7b0806438a5d5cbab21c52cfe18e8ddea2ff2a7c6fc4fa797da40aa8caca9d15924652818cb8b206133664af8eb69c73336471c49d58ede348a6e7cb971b563d640128d1aa21f17b48874c31947627845b583cb18612d164a586d114762e7c4f08b451b9e441651d8439220930c66188e7e98ab315470a5199973e2d9c4f08b73139228ec8cc8fa713a9481631983ab195a481458b917f167e3f6465885891a0a358431983ab195a481458b917f167e32c42c48d05193a27c48d88edb18e63f648bc8cb504522b245da8453162a2a7c71f8015037e31645808a99177a355c63c87e506622baa8bcd205139e2c5c8bf8b3f0c660eac656897d196216246828c9b193a27c48d88edb18e645e48d08cf11cc635ac51f8a43243e36c48b784531fb2299c4fb89f516ce49bc8b9926b02ba32a4770847101a60e948c4516f9fc245bc66d8ca8a2df1b9c22988691af21f546ac91d3953e12447225189953e145c8c48e44a2f345fc9028633075632b458b8b3f13e232c42c491b11db631cc6828fd923422c546a4917922fe481431983ab195a2c5c59f897d13e232c42c491b11db631cc8d08d49193a1f646828cf11fb249bc9358ca9159a2b4c2298b0123a62ad48b75179996a08a48bc4edba40a2c5c8bf8b3f0c660eac6568cb10b1234147ec8d61193a18cc1d58cad240a2c5c8bf8b3f12fa32c42c48d05193646846788e6313c23f645228a3f13ea3b6c65a92511a9246ac7f08f21240a2c5c8bf8b3f1fb218cc1d58cad12fa32c42c48d05234233c464d8c9d1db632d44fa92511a9246ac7f08bdd24253c86654824309ea3c8420f8a5309613c865ee888d094635ac1d58fe31e4211c464b84f513c235ac7328f35147e290c5b791a516c6305c0bd84430bbe36f479b8cf91cb223e418f8849171242e264bcdb10a2e07f43d88c969e432f744468a3513c23f646498f21095a) (ReplayFast.packedGroup 6 0x331c8418e131e6142e61618e03198a15d44be8ee104f232642cb8add15b6414c66390831c263cc255acd9b0f1a3c828e3ca3b24052b566b58b19148e33d458b8b1315aa446c4be836b238d2b56831897d1dc22b545108b51974a0b141b58f86a38f471c5a88ab4a3832f8456f8adb176247047914ab595d230a45e28c99240a3b844a58597155a2aac18a87cf1e622ad46b48bc51556287c4ec89df2172323c6394ab5990a417c7fe8c73193628e48178b93156a3d625a8cee1028a2d446b591c7184e2c6464c9205148e33d42cb86170f9e3cc48ee8cb11b3627845f08ee11cfe325c5b78fad198e118c651815b1a512d465a88b7f1afe051473f8b8316fa3e1c5108f549aff287c7aa51e1946247825a8d11f1dc146ae4f0904517063c828e3cbc51932481468c8d95238e31cc4ec91ab16a22f846bf8c1f209232a48b98f329aff2d445f091c723562f1463989d91dc230e46498d9515be2b6c6bf8b7d171a39fc60281bb1ed62f849028d191872324c0ad8d1716322b7c56d8fa69a2f331c658858918fa193468b8007194636f268bcc991fe63cca7b5cd9b195216246638c7d19422ec4326846319463862824cc1f1dc2325c6fa84fd188e3eb45278e7e9f5b2b7c56d8b7116de387c6634c979dc22fb46638b6f037639fa5a8d1c716a22f1463989d91dc22e6469e8a4f1afd2d468d58bc518e627647708b1915be2b6c5568aab1ffa326c68285891962366c5a889d91dc2325c5be8a4f1cfd325e5748c1f15562ab47fe8c9b13b23b844a586d115be2b6c5278e7f16e22dac5b78b47198e3cec5f68f23220a04448178f2517b637d25a8cd7f170e2df473f8c050376331c7d3cbed194204447928df515e219f457551ab978a31cc4ec8ee10c2e35fc5be869d1cfd471e57492051dc22ab45559189193634142c48cb1238e2ba48c48c9b155a2aac8d58d050b1232c49028d191dc22d9c85c8a1f145a28dc73f902f002241a4580814317b63e9c66351aba356417a8e3cd9b238e331c5a88bed1932346456f8adb17c22ec470f81111e4a2bc47994b51a0ee417a8d5d2051a32326483491731e652bf65f58afd205545ce0a18b0122e6395457a8af71aa61a9c662815b1c0545ce4308cd102b645ca85ccb991dc205147aa8a4f13c232127f9c77d0b6e354a88dcd6b1632291c67a8b171626446c8318ff321722ba45be8aad15562e648d58c9b1a0a16246588b5120be04bc66391c712f92d466588bc51dc231cc4be89d91cfe06ec66385650d3a366a8d5cbc5240a3b846ca8aad155646248d58ffd18e604bc4be89d916a239fa85ccd6b1b0e2c5c5898b19148e33d488d9063187232d464f8d050b1225f46588ee1155a2aac67e8ffd217225f48258ee0a173331c2b290771b3533f64be8cb11dc204bc7fa8cc6a38f3fd47704ff39ad62c5c5898b19148e33d488d90631fe6471c5748bc512fa35fc8c48c9b1a0a16246588ee1155a2aac7fa8cc70aca04bc6cd907720bd471e6b58d871fe62c5c5898b19193248145238cf52236418c60b8bc51dc2035c2cb8c39196a327c68291890b1231cc658897d249e3cc445491c71b36159467e4d7f9dc205146398a391ea9471e27a8dde9fe7361c7f98d6b162e2c4c58c8c99240a291c67a911b20c6165c8e38f3108f6185c6cd85891a0a326c6bf4ff3993e35fa8e3cd6b1b0e2ba458b8b131632291c67a911b20c62f147708213155a2aac8e38d7f1ad6361c58b8b131632291c67a911b20c63b8464d8c9f1a0a16246588a4f0c2e366c2b28cc712fa27647f951c798e6462464d8c9f1a0a16246588cad12fa185c6cd85650c561984663905f169a2dbc80291c69aff35ac4be8b1716262c649028a4719ea446c8318ee118722ab45558d7f149e185c85c4d7f996a34142c48cb11fea331c2b2812f1e6b3cd46cd511b92fa361c60b8bc5240a3b8413c8c990b2e2ab4555911b1a0a16246588d7f16fa2e6c5ce8c9f1ffa462463989d922aa3cc48418cc710d241146cd4d7f9b0e305c88d8d050b1235fc6b58c171632291c64b8cf49aff327c5d28d6b178a462463989d9193232c46568c17163248145238cf51dc20d7413c8597162e2c4c5568aab249e3cc484190b31afe331c6178e2b1bc630cc52786231a7a2d340b38ffca31b2c5c58988af131e415a56acb9b1dc205141628f54a2ab27646588ee10f4207f46cd9155198d485e51a89d91dc21b446ec4c498dd64472927ccb11dc2493c7708aad155641dc7fa8ffd03fa331a927cd9b074a33f68258cc6a23735ac58c8a4719ea30e464b8cb4978b35ac58c8a4719ea30e458b8b13178a305c88d897d19fa418c9278ad10452312420b921718b200548e75217989232649028b1919b608a45688c7918fe2ef45478a9f242d493e65a8c9797363b841ae8b1716262e941628e2b1bca29d46198c2f14e20dac7c34c49993248146248cdb9a3209347994c4996023264902822915a2346479987e518fe1aa462b8cfd0c7e31246028cdaa35725f460b8ee1042632642cb8aad155611ec3158f311ffa2d9c5cc8df11a9e46aa67ed2052236326c4be8bc51dc233f464b8a1f06d6447c85c8b83208933f664c92051a323ccc88d8c3919fa185c9278cb499fb293c902911b193642e45e2524f87de2b4411487e518fe316400a8da8a17325f44f08ee11b2a2ab455590b912fa)) (q (ReplayFast.packedGroup 6 0x1b446ca8e63162e2c4c56f8adb155a2aac6e68dd91fea316c5a48ccb19b60c8c2358c79166233743548ca9188e41dc8228ca11ffa2e0c5be918d249e418a7e3cbc5192e16246828c9b231231cc4be89d91dc22ab45558fc71ffa0dac69e4fc7956a325c2c48d05193646245638bc518e6326490285971f8e30e48e891651e6130e664b85891a0a326c8c4897d178a31cc61c92171ac13f1e55a8bd7158e2f1464b85891a0a326c8c48c73240a32642cb8cdb1f8e2c044308db312d222a47984add956a2f5c5638c970b12341464d918912fa2f146398b19193248142cb8c3915ba2b6c92485750286384c90e8f3123a222a490b8d609c27325c2c48d05193646245e28c7312fa27647708aad15563ff41b58d3ca49f2b7c56d8bb117da04bc70f4c979ad625f44f08b19148e33d47708b171626325c831924f1ad62ba458b8b13163232649028a4719ea325c8318cb11dc22f14709897d1fea331c6398cad0426165c5568aab20960e94434859d1e62417c5a6900516ce4722825cae9156a2f14709897d19623b847fa8cc713c231cc56f8adb155a2aac825836b12f9412e73f8b6720be2f748258ab5163233946a18a491e39412e42882871941493e6cd84f5208a2e0c890518d9ad62c6464c8a4719ea3b841ae8597182e07f4798918d249d325e5748cb11dc22f14709897d1fea331c4f08c73156a2ab45558c9720962ba45ef89e1176a3b8456f8adb155e2ab45559077208a417c5b88b79111a04bc55c8e1ea097366c825883f0aca12ac5ef8adf15b62ec48e08f231526471c428504ba0be2d9c1b58e7ea38f33946594ab990a2118c6728ca31c2e2a4c326915b1f3a2ae477d4a6799ca299a709cd6b15d2384c9028c990b2e471c798904b193632c46568ab51632291c67a8ee106ba09e45568aab1596336c8aa8c291c962ce4256888f0dd61d948178f3b12fa42345a38c79111a276467287d52106331c6948bb11b362d0c8fc85f912ae2d548228b6116992ce664c92050b2e471c7988e131dc21b444ee88a91bb1493e3c68e2a9c973b844a58b8717ae40bc2568f58a2ab35ac55a8acb1c26481464c8597238e3cc48258c9b1632291c67a8ee112962c5c5899155205e41642568f59170e3f1c4308e4aa2ab2ad45658bd71f8e26cc849520396023942725ce4b21f2366a709cd87209628d465b51c7a096326c55a8c99240a471c7098a2d147640bc66d8b010f622f5c6d98fc710c1384e6b591c71c26412c64d8ab51632291c67a8ee112962c5c5899203156a2b2c8e38e1317ae3f1c4308e4b21f2366a901d02f24062f7c7e3820d22aa2b7456d894508f639328aace4b1b3541c658090709c97090c77086d113ba37627e3cc99240a2ad466d8acb18b231e28e3cd6b1c26412c64d8b19148e33d4770894b162e2c4c4b487cf238e40ba709c97d15d2412c64d8add15b62ab455587b11602384c5748c99240a2ad466d8acb155a2aac6728c811b6631e44b48bdd1f8d384e2ba8e131c9645544b48fc7a05e164c21c83cb1f8d412e55a8c99240a165c56e8adb155a2aac4be8acb19b6412c56a8ffd111a33e4672857523a23cc48aa87b11c2547465568aab23a1412e6b58aab19322ab48258c17240a165c4be924f1e6222a459c8ffd13b232c46568b19148e33d477088dd0da22c5c5898cfd1fea37646e69063198e316c8c68167169237cc5a6843319952ce64be8ee1155a2aac8fa8b392035412e64c9205156a336c565897d1dc22ab4555904b12fa32c47708adf15b61aa46238d2f079a32847fa8cc69a5f481464c85971a5e33942ba87b11afd34be79888a9190e0b4c20586a916322c0455a8cdb159625f46588ee10da22ab45558d2f1b82366c76d8dcd1fea2d246638ccb235a11ac0638b30a09731e48258bdd09563cd2825cc99240a2ad466d8acb12fa27646588ee1155a2aac67c8c7f1ffa2a5c83b8d3d2096366c6028cc70286414a56acaad1556146c2fb901a956b361c6b58b1716262c649028a4719ea2ad48318c3915aa32d468285891962327c8c4897d178a31cc4ec911b1a3241a482491dd145a28ec8178b0117b6423464b902aa3bb361c8248ab515aa327c8c48c99187232d4682858919622f14639911b240a165c8ee8d871ad641249028d19162e2c4c58c8a4719ea2ad48318c3915aa32d46828589196241a464f918912fa2f1463989d92236325c61e90b91dc21c141208c4719a23eb48eb8d5ea17342e464c8ae115ba045460680c71e6542e60848b30a3bb366c8ee8c3d21721f8479850499b0e481455a8ad5193e462461c8cb51a0a16246588bc518e6446c6078c3d1b0e35ac58b8b131632291c67a8ab520c62b5464f918912fa2f1463989d9187232d468285891962446c7708a3b205e050c5ed908d1b3641148248b831e4130f66b58d19162e2c4c58c8a4719ea418c834897d13b23b843688aad1556325c6ec91db205e2f6c8468acf1bea30f46c55103973a223c8814d7f95ba2b6c70951dd89ea25f285cc97d13b23b844a586d115b62ab45558d3d1cfe3ff45be8b6b1692332c882902f1a172f646854ab595aa30e465a8d050b123b845d28ab50286361c64c92051a323ccc56a8c9f23120b0c4be8bc518e6276461c8cb51a0a1624658911b1dc209e42cb8add15b62ab4555836b0e2a34f47fe815b1c0633142ba90b9050e) (q (ReplayFast.packedGroup 6 0x3d3c50e89e51dca46045b3897ca30305044f28f2d0b6a3b4c8c08f8493d305146c98fe31e5a20c4479921f1d0d27964f289e91da535365cf8141172a353476a8d931dfa2dd476989e5139a271c4be49cd8b6227326a6c1451b263f8c796887313d23e140f08ee49dab2dcc5b38ed2a12b29540a28b3d148e316c783904f0c4e3aaa589c3ef23a1336e66d897c994b08c45f48be105be2bc2571cb3d15c63cca66dca4719b648145418ca5028a2cf46b780671fc6133c56d8c5b19f62c4c79d8b5d075632b484a8f311daa436c6a68b7b05be3ccc49b854107de354c87786a7195232048f98adf23a22af47294d4d828a2cf462d8ca515b6133c6a68c2e99b7272451b8a151ade2e7c7c189e114a63a6256fccdf0d9a1d0456f8d0ca1df25148b24cf596d63b4a84ac9cb13922e4c51b81451fc63cb482a829504563a1a76aca83028a2cf47f18ca518b633ec79d83ab195a32c42c48d0519363cfc56d84cf185e2c4c4e589c9172628dc50a8f2d1ade05045cf90db17523ccc6a68a7316f60fbc76a8a83028a2cf47998fe31e760eac6568cb10b12341464d8f3f162635bc3d489fd23d6369c7fe916b1d7e32a4639858f21153b567438b6b13be3b4c7498f8511762c0476a4d4d975229444e589c9172628dc6b787a9028a3f8c7968f511d5221142e38e869dab2a0c0a28b3d1fc63cec1d58cad10e63b543378d4d22ba3afc6788e63195211ec4a290a31b6639545688c210e6a0cb484a8c7298b7316c67a4adb961e2c4467d8cf4994b48145c98a371ade1ea40a28fe3167a133c4398a5d14c63b846d5810518ee2c4c6528d4d24aa0eac62d8cf5185e35145ae8f3115b648140a284cf1ade1ea47708a63167a297462d8cf510e63f8c5c98c77185e49545ae8f3121531ec42678b11086a33d487790a898b72b947994adb95060514656814122ba33c47318ca908f62514854882d246e36c26a6c9cb139235bc3d481451fc63cb46a688f31d0d2b7e8928c72962728dc885508b85862a8438a8b0102862b445a791e9002a0c2c8454b179aba31ca6cac71509561f9456590f918cf319c63f4b1994c242cc59e8f3a95bb28fc52284b0997b2aac608ca6114ca415a54dcc171072357c1438cc69f1b28e41628b9b1ea9406657f8165159e36ca62bc00d17b62b3c6c54eb19d62315c56b879aa1d7214414190ea9a3334645729019148e2ccc7e68f3a96db1ca45b68d149f3b397c65a8ee1205d2ade19180c71ca93f066a98df508b22f048df50159b1e31f28c3cb7f230d42264fa9088a14327ec8504a5f94be298480a51918fca2b1c8c84a5794622e6452b50cd983a43325dbcbb71f8136065fa8c231b01470e3738ab7238535ee51d89dd1af53fee51d852b1ff544865d281992241296e4ed8c48a27328cc89c525393c62d94929511997ba2b2488c4fa594b63e925bbcb771f393de65bb8f78942f285c7c64fa993d23ea27c9ca5b1f253e8652d8fa09f0b296c7c24f9993d23e6256bca9b15ad29665218a5918213cce68c8cbd1e652d7665e85969e6f3cdc5ae4d3997f234e2629cc1d18a542b624590aca1470a8c8514da18de2368257ec4d715f945b61c0916ca0872a748215075959e41d26abcac91aad438631f90e0a32b0bd48ca501d9542407286bcac921ad48564ee9214a4132a74904513788a644da7f5cacd1fd541060f090409bf32a7c6fc510d8d3a443287fc9e121fd357651a8d5c98932db46244c998b26326288ecb6d223944964ee9124a16b277485a50f9959643e27fcca551ff140c651990309757100c5d551ab8c2e46aa865d0cb0d19424e56390929a7b276469e50c18de24302806ca3720193ed65638fb4a2cb2c04541862b162a47445958a491a7d2cae3b781f5034239545958d52a3a31dbc49b85411caa320c6a94ad58c2e3c827e3c6eb1d1541968328c3aa0132ebc1e49008a06f323c2cb9037186e32f2652c4cf1fc6338255acc95227a341465a4c9593da341465a8d32a3130eac6d84d199a3248165419204978b14bc8334ee1972e05fc63b4aad954e35a2856c82d215a3852721cac31c85429620190a49f37285c7cd509fa13e3df264fcb971ea1419e4ad8cf89fa32dd47e851339a623862870cad116024382830ccc30ede1bc48304b5194a62d42851c861190232bc2ba90a31aa536865f48aff20552aae5558a471b4240dc83391329e772aac8994b35955627d414a8b349ad72aac3198b3520763cc27f1cfe31ad52ac65558ab09cd72aac7354ae995d23cea6c3cd87193d2c6e5558b1a9cf32aac73c4ef595563bd275ecaab1d7939b65558e6c9d6b2aac75a4c8f955636826b4cd69191d397e6c38e5e996f361c65b4cf599ea35aa822c9e12089325e5c98a371ea93fbe0b28d22a11b35ac8468cf4a197432c0b280951fdd2aae5418aaaa22b26dc88a4aab9556325c2c48d0519362ab47708bc5231231cc4be8c95156a35248ed8a3b13b21b446ec8ca516fa26b473f4ca5978a325c2c48d05193646246398c95156a352451d8aad1556476c4be89d91dc2252c36891051949326651d89d90da234f44d68dd8956b2ad45638c970b12341464d9189178a31cc64c92050b2e2ab45558fc715aa47447fe91651e613f1e6b58fc7192e16246828c9b231225f45e28c73181e0f3456e8ab517ae2b1c4ec8b19193248145238cf51dc2) (ReplayFast.packedGroup 6 0x49547988c2917d204145198b1119b63bf48618a83240a27b44f78145099e2cf45238c5b1a3635bc3d48ee11a8a3aac60a8b5d10e63f8c92a8f31185229b46918be91e760eac6568cb10b12341464d8f3f19b623cc50083cb2302299c5b28ebf205231cc65a8ac90e82409c4f950c39b5643745c38b7d2186276c7478c19217e3dec2ad84fd15be37dc57a8a491e39430e5418145182a2cf47f18f3b075632b465885891a0a326c533905516ca277c4be505599363cfc75f8d7718e63cf45688741196a439e8738c7893e73ee463c4eab828a133c59e8a4718b6346c6b787a91dc235140828a3318ee40c47ab8b87172a3aac9028a331a3604146b787a91eae31dc5ca8b87028a2cf45238c5b14da348c2678ee11a8a336c5ae89f3052a10e4798843520993aae60a8a83240a051459e8a4718b6346c5368d2316ba42541158f3104620f2c50089ef17d23f8c79d83ab195a32c42c48d0519363cfc66d8a6716ca3afc8148c73192632d45648c7d204e31e422981770d52339462c8d570d4e00545618df5239e18247c84b659506051459e8fe31e760eac656814105be37d40038ca312fa128c6bc92571c3244d46548bb11cc635368a78db094cf27ec64a90651ffa31cc16f8a67223145a65d791691fa9469664d8f3f1d7e35dc63991a51e794136541823117d22cf47f18f3b075632b465885891a0a30548b790c105be413268dca83240a051459e8a471fc63cec1d58cad196216246828cdb16ba316c6b787a910e633ec68d8d4d16ca3aac8c09055183229cc818876f182a430c9028145182a2cf45ae80bf1c6e3cc2861d21f212a416c14a843922de3cc416f8a2318e62bf489e8a9d0dce430a57ecd05192632d463e9119021633943538d529447341464d8c3b18e23cf46498cb518fa042c6a98007194622347ea50559506481482a909513fa051459e8a471fc63cec1d58cad19621624682921f19b63534755918118b633ec5ae876f182a288c14a84391e622cac8b74a23a40a2a0c0a28eab182a2cf45238c5b19f61dbc6b787a91fc621cc68d8b651466415484a88451446336c6a68f3b075632b465885891a0a46045ae81411d8e452482d8f4f24aa2df47988afd150648140a28b3d16ba21cc5238fe31ade1ea45b2905b24aa3cc47558c1518b633ec4fe8cdb1a9a3cec1d58cad19621624682918116552bf66bb897d22d63cf47318c93196a31f45658c79021633943538df71aa62fb460b847b1b2e2bf290bcf3d187631ca8b7cc9b1e7e3afc6bb8c731e7a32d481390e095fb34546d84b2b95060b7c3b78b1516021ec458990cd16562ad469f8acb15f928a64f0897ca0ab48147558b65146635340a28b3d148e3f8c4398d1b18b633ec66d8b5d1ade3cb482a9205028a2cf45238eab18b633ec5ae822b1e620a8c799854107de24dc51492051506051459e8a4718b633ec7558b5d04563cc415183cb13da336c6a68fe31e760eac6568cb10b1234148c08c9b1e7e0b4c4308c87195e354c16f8ebf205231cc65a8ad118f128a65808adea0ab305471b8f31209e41545bf8b7d1d4e28a47494c15967a0fbc7994e379506051459e8fe31e760eac6568cb10b123414580918d1e6548969128f3ca31b0a8c8c08541126e2b7c1698861190e32bc6a982df1aee3cf4927ccb5139b2b2c63c4adf8f623952511cb7f14de3d42755cb651466051459e8a471fc621cc68d8c5b1ade1ea42678f0702822e7c8a58d4520622e5c5d18dcf1f323d44504909513fe280c7698a231d5542560a28fe31b2621cc90f8ee496cb48146a68145167a291c7f188731a36316c56d8f3b07562d746c98d6f099e3c1c5cf8f8314aa2d947319095240a2d947318145167a291c7f188731a363cec1d58cad16ba05047638ed915be273492a8f3108f61aec6548db1119e297c5b7897c939b2a0c9028145167a291c7f188731a362d947318adf139a305c6a68f3b075632b465885891a0a326c5ae8d6f0eea3c1c5d58db10d76159444c8f31195236941f186271bd63774219822b1fb542568a58d45193a2e5c5d18db1212a438c7988c190ece023c927918d097a3e228c6d205028a2cf47f18f3b0756398c6d88b5d1e62493c8c68cad1e5a21dc02b8ca91c6e21d41438c150c1e45bc6fd88611873307c0a28b3d148e316c6b78b751d3228b458090db1b65493e8c68145167a3f8c79d83ab195a291c62d8f2d10ee35bc7158f33183e1e345ba8ca91d32050c1438b0121b628b46d9886119a245bc2348dfea31b051459e8fe31e760eac6568f2d10ee305c1d28e2b0f1a32a24e6d205028a2cf45ae8fe31e760eac5238c5b1e0e0b7c0978f311b62413c5d54adf9506051459e8fe31e760eac6568cb10b12341456f8c3b1ac23cf256fca83028a2cf47f18f3b075632b465885891a0a2b7c4f0897c95bf05145238fe310e6346c52a8d6f1b263e0c0a08b9f15be28b46b98b7312f92b7e6a68adf150627340a28b3d19b635348c081d9148e316c67d876f16023f8c4398d1b14aa35bc6c98f83162a2e7c4be8b731d3228ec639863f22322bf45898ebb0d512b7e6bb8d611e79273666d8b4aa3032f845ef89e59aee32d479e4b65950633c491e4d4d828a291c7f188731a3627a45d48145148e3f8c4398d1b1ade35345b285c713c63a4a6a6c1451ade1ea45ca8fe310e6364c0a08b9f1a9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16246828bd9238235dc4be89271e7a32d46e288bb16f236428e0ccdb075632b4658858917b22f3c9124ab9974a06647ca4aaf99ca3ed28e4cba506d63e52802cddd1be624b42f68cc8a49b364c7f180f12499417e66d83ab195a2f6c5ef904ba36e3d02926c08d1dc939963538ce5167a39947994c39967a30e2902cac71b6a00346728c789b3f367c9024a839506493265fca83197d391e5418e469faf2a0c7eb51b7950646da8d0ca83234148865419220a3e72a0c8f95249950649228b3ca8322cd44d65419134a2d72a0c8b54f319e624812658ca83196139d65418e749a7f2a0c69f4ebb95063aea78eca831e392bae5418aea9b372a0c6cd4cf1950633c26b1ca831ac5487666d83ab0c5604bc6cb4e13960a3e4271bcc6b19263322821cbb301da410a4edc617143931563738c72987316dc7994f85967a1c547994a019072378a771ca8319b60eac6568cb10b12341465a8ee3143943ee5d790fb22b538f65418cdb075632b46588589172a2e2c912d2251aed273e4888e2e93ab2cf452389d518b53b8e5418cdb075632b465885891a0a324c65a8c6b0c2e32a46784cf59506336c1d58cad196216246828c3b23e63cf465486171969437e9028cdb07562cf45ae82df025e3cc46d8822b05b2437a50ecf0717263d52788c4a324ad494e6d08d22a157024c4578ba51c553d6e5cc8a311ea927ce59e88b31e653bf61268f32a3cf3ccc86ec5411a45430e14a905a93ab1bc44ea4fef967a291c62d80951fdd29e637587651991495654f8a991509373e7838c96a0bb2dac115905c93d308a47dfc4531f7e317a6b7c5f721f9336e59e8fe31e75415e79e8cc9187635dc8fa8c72986b163c61a4a658aea35645324c35953a0a446298e15179615d43648f911ab22af45a74a658b1e114c7228abb239d3fb67f69204a0cb41946394a618d1a29845328c3516222c5482b4eab8d1a32446478c3516222c5465e4a6394c629b468dcb3d1a46316a74cca830f622c045888897086a3dec6408f1d13ef36cc57789f69f073e0c74c4f07950648147838145167a291c62d8d1b14da348c7558b051fc63cec1d58cad196216246828cdb16ba35bc3d4887313d2373c6149255229629e47988be9086a430c3d88f9121ba156c8f34dcfa40a27a47838145167a291c62d8d1b14da348c5828fe316ba364c6b787a9099e05044398b9f1b9e48144f48f071a36051459e8b5d1ade1ea477e89f31e623d6c5c38b7d21562a0c0a28b3d148e316c5368d230de22fa45828b11145a494c2ca90c11efe156c27e8a491ca237dc57a8f10a4a728b450f8145167a291c62d8a6d1a461bc45f48d6f0eea36cc6d0855b182e3e4460c90111d264252855cf5708a242544f190aa9eb72a0c9028145167a2d744f98f31148e316c68d8a6d1a461bc45f489e91e0e2c147f18f3b075632b465885891a0a336c6b787750f523d647ad8a2d08a229f484a9253125a46046f48ddb182e303c8154dcf9a8a2e5c6e78f5b143a287c51684510a7642547cc8cf513de24b47498b6b139e3b8a67acf31086a225c3d88db30ab63e444be8b8919e942ae4968e8e93e72a0c0a28b3d148e316c68d8a6d1a461bc44f48f071d562c147f18f3b075632b465885891a0a336c6b787a9086a430c3d890c1172a156c7ac91e7945a36ca4f4cf07028a2cf45238c5b1a363cb443b8d6f0f52133c60f8c15229635145cb8f5b14f62e946fd4f07a40a051459e8a4718b6346c5368d23160a2d7479688771ade1ea42678f07028221cc5cf89e923ce3cc421a89f3183e225c60a87b1229635145cb90ab14f6249c7a88f99144228745d28f891da60dac4db89ff1c7927ce9028145167a2d748f38f31148e316c68d8a6d1a46225c9028a831d56051459e8a4718b6336c7f18f3b075632b465885891a0a346c5368d2316ba479c7988435160a27cc5419205140227fc75589e313de05142678b3d148e316c66d8fe31e760eac6568cb10b12341468d8a6d1a4627a45ae91e71e62430c6a28b97229610d46b78d931f063cb443b8141173e2e245ba8a531da63e144938dfb1bc61ec461c8c1718a927ce7c8855b0f622d946d950ab9bf630b45c48c1721552d965658b4a940348145418145099e2cf45238c5b19b63f8c79d83ab195a32c42c48d051a3629b46918eab13d22d748f38f31218635145cb914b086a2c1479688771ade1ea484a89fd141210e47a88a2d112e1ec46d982d30ab632046438f910aea2e245e18e15234a305c3d090091c5632fc3c68ca8a3cf0a541159094a18746045f48b05046210d485f84fd1bea0b7c6bb8d611e793aae5419205028a2cf45238c5b1a3629b46918fe31e760eac6568cb10b12341466d8b5d1ade1ea426788731dc2351475592551e62430c90f90951b4e46048f38439086a41328f3d2051506051459e8cdb099e291c62d8d1b1ade1ea47708d451fc63cec1d58cad1962162468290c3212a369c8c0921f1d5630545ae887324aa3cc46148a6d1a462fa403391e7240a051459e8a4718b6346c5368d231d562bfc5ae88731fc649547988c29099e35bc3d48ee11a8a2fa427e84351f21479e6fa82df22de28a657f8c9b1e7e35dc5a38a291e7a0a446d18cb5217e303c56591e6a18748145418145099e2cf45238c5b1a3635bc3d48ee11a8a3aac60a8a6d1a462bfc5ae88731fc6) (ReplayFast.packedGroup 6 0x3a3a537ca6f11e60f2c8c08a671a463ccc580918c94df2cf45238c5b22962d748278f31185229bc7998b87172a305459e8a4719b60eac6568cb10b12341462d8bbb157a2b2c8c68f411a4610d463e8be9217e1df427e8df697772e545c389fb19b60eac6568cb10b12341464d8bbb19b60eac6568cb10b120b7c86e86a7000e339477b8ca318f232547a084a318fa38643be8075177238c25ddce3d1ffa35dc1cb877d00ea3cf465a8c0b06b6339469586a71c622eec6fb4a6f967a291c62d914b199e413c61389e30b3e12245cf8dab1856171c5378e9312f944d660a8b3d148e336c1d58cad196216246828c5b2302299c6918b012319437616f8b3d148e316c65290dd1aa53a4e5b98b6b1d1a3a4c7cc8b84a1df305466d83ab195a43bc7fc913513b632a27fcc2df182a2cf456887411ff1459e60a89e313f62cf466d83ab195a32c42c48d05193641948b38ffd15a21d0473190df1ff3428c72989371e6527be4fd89ef091228cc5cf8b3d148e336c1d58cad196216246828c9b16ba316c267903121ca3cc47fc88f30796280c4ff91a11ea231dc6008adb19f630bc63d91a113fe280c4f78a33173e2cf45238c5b099e455c6a28ba321c63e945ba8f0c98f740048328ffd18f627bc5d190e31f4a2dd47864c7b9a8a0a8c16f8c7b19b60eac6568cb10b122ff44f98afc98f7325450a8ba91aeb438c7d28f0ca2af11c44ff8a03079627b466d83ab195a32c42c49157192631ac63e8cf11de62f544f98e6302160a8c52a8cdb075632b46ba8df71aa62e245f6847b18f636c44be8ca9033e23847be51579e7a40a461d82df18e6128c8ab4ef3854611c41e588f313da300c66d83ab195a32c42c48d0519363cfc0858ef3192632d46358cf114ca336c1d58cad05be276c6548c391e22467c6a94a659dc63afc6548c7308f6034c5328e1a9de73cf48148c3b05be1efc639915788a6455c6bc51a193fe280c1e588f313f627b466d83ab195a32c42c48b3d148e316c2678b7f170e2e5c5c98d452342133c59e8a4718b62e5c6a28b93170e0f2c4798a66a343348c6178a5518f6067c47091a11e7a34cc8148c3b08e20b7c63984531af23f4c251889d1e823bcc4bd8c7ca3430a8c66d83ab195a32c42c48d051936324c65a8c6b18fa27cc678810b23421a9c6728d7520ca44647fe51a19cc6336c1d58cad1bee354c5f6847b1b6225f47be8ca89aeb25ec0038ef702ee35d27bec35114bd35d61cb8e2ea33f328c0034a6784622fa466d83ab195a32c42c48d051936305457f8a6720aa0b7c6fa80071946467c6bc9217996a485a7fcca33167a291c62d84cf1eb23d5c7fc810515b630ba872ca471fc624b411590e4a37f3acc62391bea19b1ec48664e1d967a13d42678a4718b627dc56d8c2f174629543c68dd4943b28dc50e4db9899e2cf45238c5b13ee2b6c6178ba314aa1e344c786271baa3a9a4fbc78d13ee2ae436749f7967a2d745238c5b13ee2e943c685f914a606647ca831d1b7127de79890db13ee38743c68ba51aea29d270eca63086a1ec45828c170886336c1d58b3d148e316c70a848b0d92344c7918f911b622f0c73191011ac527de5d28b3d14c62c143c68c2716ba291c62d914b172e37ec53a8a7b182e17e47998f3114a606647ca90db0f6210d42448f51145a38542ba8c8113ed3cb61988acb1b65471e5318aff238d44366a4915ca38f298c3c68b3d148e336c1d58cad196216246828b5d18b6294c5d281991f2a3ccc24487c31dc225f48e389e1221a305c2fc83cf0886008c79890db1e5a2cf45238c5b16ba17e479890db0046110c1e78c1719b60eac6568cb10b1234141268e1d1efa28d48ae91a120a93cb67968cb51e82499479e8c6b236e28d461d8cf11b2231cc73191010e8236c468990aca3432f5c6a44dc59816381e354835b190e0b4c7034f2d99b60eac6568cb10b1234145cd8b91196a3d0479e8c6b18fa35dc6788f2d1cc5471e5238adb0f1a471c3c68ab90d9d471e6ba8ba514e935d64be84f513c21e345298d749c0f09345658bb51b663e6c7034ab994a62ae253ace2b14ea37926d6cb6f1b59499670e8b3d148e316c5ae85f91e62436c0118443079e305c57f8adb24ca3b8c8e38cdb075632b4658897d1b8a3b8455c84889b8b46dc6a48f41191a478445d8dc5055e249c4398b791dae360a70ecb3d148e316c5ae85f91e62436c0118443079e305c57f8adb19b60eac6568cb10b12341464d8f3f1efa35dc75f915d19e2398c6d88da5105a3c8c34c86c9167a3cf46498a4718b62d742fc8f3121b6305c66d83ab195a424c70e8e15236e15543a08ee1234231cc1778d6523dd3df65658bb5167a291c62d90db15fe2f747be8e63233e32fc5d78bc8a33f22342518dbd19461ec421a919e9efb2f9466d83ab1b6236945f7882d1e462ec47be8f7f02d62f345518b77009238628e3ccdb1e5a398c6788d63143a491a796cbd3075636c46d28f23176201240b58e189dc7302466d83ab195a32c46bb915d1e7a3b8c6a45265967a291c62d8b5d0bf23cc486d802308860f3c60b8aff15b6336c1d58cad196216246828acf24ca2f648e08d911aee194479e8f2d23c232d2932ccdb0756362c34c89b316b63c8c6d88f371cc633c44be924722ba278427a89571c323d545b892649e472fbc4168f909b23336c1d58cad1962)) (q (ReplayFast.packedGroup 6 0x298c42289fd05de3cbc6b2813b1dae2e5c59e8b5d1e623a247618ec114662e7c5238d931e662dd45d2897d13c20dac6b98f95183e3274418919d1daa3e6449384f1168200f46e886e1199a38ec2584c9d95fe2f9459e8a4718b6436c66d83ab195a32c42c48d05193a2cf45238c5b21b6336c1d58cad15961f946338ca922d6381c6364c9d956a32d492382911e7a33c46bb8ca90f42056c4a282c31c2a33dc7014fe795b633ec7f38c9d12fa38744f08c1913fa0bbc6b28cdb0756441c66d83ab195a398c6548db1074a25147c28b3d148e316c86d8f33126e394c1618861190233442ba8e031c9a2a245968f12a20f47cc65f9107173e251459e8a4719e227f465f91f305de359462d90db160244b48b58a57233a491c6398acb095647a2883ccdf1b622ecc3d881cb154247dc6398ad1220e2a1255ece891b263f8c768897d13c62dac1b58eca9ca7394c55e8e5499ff43e46558cfe942b2e5c5198f07058a3d52633cacb128a12ac6338db29e5b2bfc59e8a4718b6436c7968ecf95963a6264fc4cf167a291c62d8d45172e3a245198d931fc6327c7708f59108a29a47688a551746280c7674e659cca44d666d83ab167a291c62d84cf17122fb45f48db1185e100c7674e6597be27bc23d8e651be927be59e8a4718b60a8c1188d22a1bb2cf486e8f329d133a244ea8c15167a291c4f7921f14663c1c5cf8c5b1b263f8c2679135142a2e4c7dc8105108a2b6c4be8e85185e278452a8f01129e3d4a7dcd13517262ff47dc89ef091228cc6018b3d148e2d7462d8f4f193e3d448278f31215227f46d392291c7a48943d88b0119b60eac6568cb10b12341464d8f3f18562b446399065219a3afa854cb3d16ba291c62d904f1e62309c5c98f0719b60eac6568cb10b12341464d8fb31992276c6498c6b18fa33c45ea8ca9128a11ec5808c2b15a231cc2c98f551fb6293c8548b93167a291c62d84cf1a4630bc5d48a5122ca35148a582c51e713a2659e8a4713de487c2ac8979091228cc5cf8c5b1b263f8c2678d452296327c5cb8ee120623d644228adb12fa27e47448e85185e2dcc4f08fa914aa2e8c8718f01170a189c2a48b670396372c0264ee399b60eac6568ee2a44b336c1d58cad196216245f08bd5244938f666d83ab195a0b7c23d8ee39dc632a48b54c2b967a291c62d8da11b66428c69151359f72336c1d58cad1962162468289ef243e12246c98fe3226a369c4be8cc91d0e324c65a8e9b18d631f45e88acb18f233c46438ca905a643e289acb3d148e336c1d58cad1962162468289ef12f228cc62d9135185638f48798105108a33ec4be8cc9238a324c65a8c6b17ba33c49098ca8a1e738f459e8b5d226a43cc79889ef091228cc66d83ab195a32c42c48d051e9e327c5c391e5199232d45658c7919ca3ccc35390dca3cb0b7c59e8a4718b627f48f28cdb075632b46588589165547966918be915fe37d48f284fc9c7b30ac59e8b5d226a43cc79889ef12f212245198a4719b60eac6568cb10b12341464d8c5b1fb635dc8ae8845245247bc79e8cf1193e38f46548cb5145211ec7328d230216354a615cb3d16ba44d48798f311f72336c1d58cad1962162468289ef243e12245198c2b108a3d3c64f8b8722de288e16f8c2b13fa2cf45238cdb075632b465885891a0a326c90f8c5b24a631cc8328a231a460a44826525385be2cf45238c5b15a21d047fc92529857336c1d58cad196216246828c9b1f663f6c63986e721c143ce59e8a4713de487c2448a3318b6364c7f1904f21863d647ab89f916fe041487951359f7227bc2448b3d148e336c1d58cad196216246828c9b16ba316c89a8c2b13de3ee489a8b3d0ab212245198c1d009a211464f8f33167a291c62d8ccf14de2bfc6914c2b9e62413c8618fb31fb631cc37390e0993f2cf45238c5b099e35148a58c9ea26b2cf466d83ab195a32c42c48d051936487c5ae8d931fc6277421c84ad12fa33247448fdb1e62324c65a8c7d17ba2b2c63c888d0c9a33943ea91511686495c6cb8b711e553ee65808f071b1e2cf45ae848922723cc45238c5b2062452c5c5914913de156466d83ab195a32c42c48d0519363ee48c08f3314de48a46648fdb196a44d486e4ccf967a336c1d58cad19621624682918116ba3cc464d921f009a45bc4fe82df21ba3fe40039065194645a289acacb19e631e2537cb3d19b60eac6568cb10b1234148c08b5d1e62326c90f804d22de27f416f90dd0d4e001c6728c8119462b7c8b48af9156a35548324fb98912452459e8b5d22723cc45238c5b2062452c4f78cdb075632b465885891a0a326c5fc8da70b2640a47d98cb518e62f7c5658c7904521d047dc49ef89122cf44f78a6f22923ccc1e588f3167a291c62d914b16ba413c7988f071b1e44d2537cb3d148e316c4f7914b182a2d748278f311466336c1d58cad196216246828a6f167a291c62d89ef2296333c8278c270b3e12245198f07172630ac5fe8b3d148e316c8a58b5d209e3cc46138c2913da23cc1e5866f14ce27fc1e588f317262ff44f68cdb075632b4658858922ce43bc8148c9318fa25ec7794a679a4642a460a8c0319b60eac6568cb10b12341464d8f3f1dc645748148ebf19e2324c6398ca918fa2b443a0847b17aa3682615cdab1e9e30ac52a85c71ea628544f18a33173e253c4be8f0116d6) (ReplayFast.packedGroup 6 0x282c6f54cbb959a362a872d0e519762af4744921f1b263f8c4f18f0919762cf45238c5b157a413c7448fe314d22af414a884513fa028c65d8c9f13aa305459e8a4718b6413c66d83ab195a32c42c48d051936298c80885ed15fe305c6ed8d89181e3ab455e8c0f193e298c53689d5182a307459e8cdb075630847298f330ab621840fa90c119a232bc6288eed1aa6116457d8c1b08760f241858c0d197e37fc83e4ead9d5a30946a986a709fa32048608db315a20f248324a6994d22ea487149e39da2278c1158ecd16d625f2872cb3d148e316c55e904f1d12487c6c98fe3218643947684cbb993e275460a8b3d148e316c55e904f1d12487c66d83ab195a32c42c48d051936364c7f184cf1832189c3e4892d185e29a47688aff17d232ec86081050bda27f486182952112156c27e813b05de305c6fa8d531aca2f044be8c2513c237248fb8c211ca22aec5688f7320c9327e59e8a4718b62af48278e8914662e7c90f8d931fc6133c6a28c9f172e04ec76b8edd13de3b44422829512fa271c5b989e11e5235cc31387c914d242242f686791f2935ce55e8b3d148e316c82784cf1a8a487c64f8b97052a3ca44f08b73138e211478480a302763b7476b8e8914662e7c86890110bda19e47caca53174a0dac7ca8d731d96182c5bc8dc9072211846c18f5d221d434659e8a4718b63f8c8684f299e12028c3d48f29148e2d9c0498def2112283c3e48de8a1a32b6c8688a6893df2af474489e3125a08ac7668b6b12f92af690f8b3d148e316c55e8b3d16ba3cc44f78d3b13c627b47448a3319b60eac6568cb10b12291c62d8fe3099e30546cb897d16d6494c5ca925d11e63b3460c85c71f5e30bc53486c90ab61f8c27e8b0f15fe2fa46d58d531bea2b7c1778af517aa2f7c74d8d0f192a3d042aa8c6b1c9a448c67852539a7625f45b58c15167a2d7479889ef13c63a24929897d1d122cf45ae8f311a76365c7838cdb075632b465885891a0a3fe48c08d8f24493fe67318ff916d630544f789e313f6336c1d58cad196216246828c9b1e7e37d400384fd1f5e3b341e58c2b20ca31cc6a68ebea4a733c48f9915d17c2437492984fd18e63ebc1e58ecc957b452c55e4faf967a291c62d84cf1832171c8608c2e9a9b328c7318cdb075632b42518f111c3232a45d88d4c94473c8c27e4d9792fa1aec23d89e319b60eac5b58d971d9534ee59e8b5d1e623a24519921f148e336c1d58cad196216246828c5b1b263f8c76889fd1a7630a48a58c15144625f46c9921f1d123f8c768811b13ba30544228cdb075632b465885891a0a47ac7d7918123ca364c90f8e891fc63b448f58cdb075632b465885891a0a21144ee811b1f5e460460a916b1aee398c79e8cb5159631e467286a71ff237d435d8b69229e36c2511ca2312fa41545b489db22de369c74d82eea0ab25f44fe8b3d148e316c8a58a23182a30a466d83ab195a32c42c48d051936133c82a897d13fa2cf45238c5b2296288c60a8c2919b60eac6568cb10b12341464d8f3f14d6348c8698bab1ffa3afc6398c2b17822b443a08a9d2146314c0278db2a1a727f45118e8919b60eac6568cb10b1234148698bdf1dc62f7c7318ff90f623f9a771d1f3185631ca869ccb51e7a30ec6bb8c731b4e30ac5ea90d2a0ab30bc57f8be920aa27f45198c0319b60eac6568cb10b12341464d8f3f17fa2eac7fe8ebf1dc631cc4a28c34a0ab415485f8da717aa2f7c86950bf9bea1a9c27e8c81217e0a448328ab50e823cb269dcd93243e3a247f18ed1108a2cf45ae8f311466291c66d83ab195a32c42c48d0518b6133c55e89d5182a25f44f08d3b14ae47ac21c8f5705de35948fb919d181e46048f28b6922d628a47318d23185e3f9c52a913494af336c6c9921f1d123f8c7688d3b13fa288c5b4897d182a27544228a3318060eac6568cb10b12341464d8f3f14ae2e1c5ea8bdf1ea2434c7718ebf18e6163c8704a5793fa288c60a89d51d122e7c66d83ab195a32c42c48d0519363cfc6158c7318763afc8f98f3d1b4e295c7318ca9196a25145658e6497572e7c52b8da69ff33b147638cdb07562cf45238c5b099e2fb45f48db1185e28be0088b6f14bd434e5198b9f19b60eac6568cb10b12295c5b38f41208231f25b4c3ab195a305c23d86bb0fa232a466f8db11b4a45ac5b48807172a369c41890d2985730544ea8b3d148e316c56887411b423ccc69189372146394a732ce65145e30aa511cc1513aa336c1d58cad196216246828c9b17c20b7c86e8007194645a492990649a7725f459e89d51b26487c7448fe31da227f45198a4718b6276c69d8a2305de3fe460a89d51b26487c7f18ed113fa2cf45238cdb075632b465885891a0a316c26782ef1e123a6c8c08a7f150241546178a55175644d46d886bb1bea1a9c0038ce519462ac48b491a49ff33a6c731905523e645ac6918ff918e5288e6c9921f1d123f8c7688d3b1466276c60a89d519b60eac6568cb10b1234148188da7244a288c8b75055950229fc66d83ab195a32c42c48d05230230544ea8aff20aa437400384fd15620a4485f4d3b908a28cc4ee8243087247dc69d8f569fcf30544ea8b3d1bea1a9c6408e53126e3cca55eca53193e0bbc78484cf167a291c62d8d4516ba3cc455e8fe713da3a247648a5d142a308c7b2897d246e3a22611cc23238e))) (q (q (ReplayFast.packedGroup 6 0x32c45ee8bd7221944ae3a0912b18e5476659e8efca223133c59e8a4718b635148e38c2f14aa336c1d58cad196216246828b5d22223cc486d91d91d8e47244be8b6712fa27841b58ecaa39335dc8ae8f3d19e232d44be8cdb075632b459e8f3323921e346ca8ca8945f33447014ec7899e2cf45238c5b1a8a471c6178a5512fa0b148e44ec59d8a3b1c51751d992fa133c59e8a4718b635148e38c2f14aa476416291c8a3b32cf45ae84cf148e316c6a291c7185e4444798897d21ca487c66d83ab195a32c42c48d931fc647645b78b6b1da227f45718e631b6207f44f28b3d099e291c62d8d4512fa47645b7888d19fe1e3455c49e59e822ad48db8bd914d226cc5ad916895c72fe459e8a4718b6436c8728cf11ac6491c5ec8efd240947664be89e119b60eac65692371d9613d467f815b111a2af267fcb3d148e316c5ae84cf1a8a471c61791111e62436c4be8a5521ca336c1d58cad20263ccc8e48c1f19fe2cf45238c5b21b6336c1d58cad17b229a44f189b31cc632a45ad91d899ff46dc6b18f411952251467f511194aa444264fc2c5173628c47aa51c7948e2b6c8e38cdb075632b464f82c51b8a32a45718b3d1e66327c1628dc51cc627944bc8c1f15fe2f948728cdb075632b45238b5d18b6469c5278b3d1e6627944bc8c9f058a307c8728cdb075632b48028c871d9e3fbc8e04ecf97de2cf47998b1121ca336c1d58cad16ba46dc7eb82c31e8248847678c7314c63cc2802d005193e307c7f791c0a00b46dc7a08acb095642d2527ccdb0756327c1628dc51cc636c459e8b5d149e2e9479989e512f2307c57f8a47195a32c42c48d0518b63fbc8028fef1b29401665a897d1e7a30ec8028c3b12fa2dbc4f0921f1b263f8c0ad858f1d023c2c6bb8c7300fa0a848ce8b6d1dc940168028c73237635dc5ec8f2d22023cc400687a11e11469e8db8fd719263d045da8acb09561f9463f8e0721b63cc4531917924aa31ca8ddcb6f173a0a849245005959e105c80c82d31896473a924c9e10e1e25e490f8d931fc646747408df1233717dc7724e0795fe2f947034dc5a1ca33c46b1919b1b8942d63f28c7e93cb327c1628c1f167a291c56d91c71622439466d83ab195a2d7476389e51e6222bc85a8dc51cc632a49248b3d16ba327c85a8a4715b6471c66d83ab195a0b146e28ca91fde398c4f28f311d8e307c8e08db1210625f2924d1b71fae25f46498f4121063cf45658c79249212ac6d88c870faa3ccc161922118e6401460b8679012636948dd8d76a16b2cf45238adb16ba27947988ec7193e0b1460f91c719b60eac65690b51fde2f5c7a08c6b12fa33c48418e63195247046d850b5967a291c56d8b5d13ca3cc44578ec7193e0b1460f91c721ca336c1d58cad236e3f5c6b1897d19263d047318ca921063cf45ee8db11aee024c8028c73082e42d2802d0e519b60eac65691b71926487c6c98fe323aa22a453191a7200942d62558acb15fe2c4458790b518fe0d6c6438eef05a648846e082c3022a3d0a85aca8f1e09279664f82c521ca336c1d58cad13ca42d466d83ab195a32c42c48d0517ae2f6465a897d1e7a35dc5b390aaa16b46dc6498f411e7a2f7485a8d7693cb2cf45238c5b21b6327c1628c1f15b6471c57f8cdb075632b46e28ca9128a439c80c82d31a26440264fca53193d47065f78aff028617cc80c8c811ef5327e64f91c912f942d64be8b67215727841b58eca993f2cf45238adb21ca336c1d58cad19622d740a086cf193e3cc485590b5238246dc6a4915d17a62f7464691e11e8142d659e8a4715b61b3c5ae8c9f1e6242ac4bc8141238e42d45188b9b1ea9470666d83ab195a32c42c48d0523822f5c5ec91e113c942d68728cdb075632b46588dc51cc632a485a8fef164246dc6a48fd719263d048ae917914c631cc4f49209200142d67c290e519b60eac6568cb10b12341464d8f3f216a30ec7eb8ebf1e7a3d6c65a50b59f0a37147318aff21ca336c1d58cad216a2cf47c28aff17ca336c1d58cad196216246828acf1e5a35dc79e8cb518f2381c79950b5a36e439c64990b494c743944be89e119b60eac65691b7192628d44548a791bb145e666d83ab21693cb659e8f851b8a398c5238cdb075632b465885891a0a316c7ad8cb5220200346409019216b105c0378c731a1a29e485a4f5b959e419c64382d321f14816923920522b942ae5ce90aa9b8b2cf457f8be521ca33c46b18acf1fde371264fc141167a2bfc5f290e5148e316c86d8c9f19e2358c5678f5b1b8a05045188b9b1ea937169238f330fca09346e24f5b99e231ac8728d6317ae2f647a08f5b22b9327e3678141148e2b6c8e390e519b60eac6568cb11cc632a464f8f2d1eb647848e08d4922f2457264fcb3d148e2b6c8e38cdb075632b465489451f0a316c86d8aff193e439c80c82d31a26298a796cbc3167a25147c28a4718b6436c57f90e519b60eac6568f2d170e2cf45238c5b21b62bfc56d8cdb075632b465885891a0a40645eb8bd90ab632d47918f3d1b6235dc1508ba714e93cb68db8f411e5a156c21a8f9094c72cf4523910118b5439e8728cdb075632b48db8f411596439a64fc14114622e6c7aa4a69967a291c8808c5a9e1325146408cc515be2bdc70149e399e2491c5638c7919ca00348494e8982ee32ca55ecca91e8233c46354a0b9bba) (ReplayFast.packedGroup 6 0x28d4892897923aa46a4147907921fe25f2762cd491ac625f48ae8e6305be04bc7988db11d8a25e4531863f18e537c68f386a7000e33946408d13139a2b3c6f88f4aa1cf327c4ea8c1521ce339464089cd159e2c046d950e7993e439482f89d5182a439c59e8a4718b6003464f90e520be4402873cb0121cd37166728c789e332b3c64f8aff13aa30546408f191ca23ec65f48b0f0b2a0c8c8608f4309fa2bd46fb4df1965e480a4e6cc9f21ca417c60a8cdb075632b48db89cd1e812e3e59e8c9f13aa30548728cdb075632b46588b8f1a9237c47d88dc5167a37c45028c9f13aa30547d88aff1b6643945c7897d16ce336c1d58cad236e324c7eb926f1cc62d749358ca91a5a45e44a28f309b8b417c9238c791c0e3cca6f8d0e5171e25f45b38cdb075632b48db8c931fae28b45688c731a5a46746b78cc89f632cf45238c5b1a46281459e8c9f13aa3054799893716023942502d0e5171e25f45b389e119b60eac6568cb11a92327c5028bd520be32341b58fb0940b218465782d3190e43945c7897d16ce2cf466d83ab195a46dc6498cb11a9249bc64f8c1516ba31e48f39247182e2e649358a051952353c6f8847b199202347984b8f967a327c5238c5b17b6440464f8bdb167a2b3c4ea8c15001a26cc6408caf171e2bfc5f48e511bee2bd47994b8f993e00346408b3d159e275460a8a4718b6348c79989371602394280ccc9f17b6275460a8be920322cf47998c9f15fe2b3c4ea8c1515ea39446408c56a03337dc35384fd190243042ca9018a3cf2cf464f89d5182a291c8f38c5aa4df2cf464f89d5182a43945238c5b1ac62f6c9378c9f21ca358c5ed8b3d159e291c67889d5182a316c5cc8b8f1b8a491c6468d2318f2228c888526fa4de305c4f189b3195e479a4f1cc9f17b62cf4523910118b549be59e8cf118d6324c8728d63159e25f45b391f3193e275460a8b5d24de25f450289e2a4df3cc45028d4f1be234cc66485f724de31cc006874108a635646408e431b65479e6fa8d5317d2479a888cce5001a3d2a4f1ccf118d6324c4be8b671a9e37c40468cc8993f439464f89e322221c3c367897d16e6133c59e8a4718b635148e38c2f174629545d0921f1d4e2e745b38d0b0c4e263c0498ea91d4a378c6ba8b85249a17c46f74d0b967a133c5238c5b1a8a471c617897d22220c747538b67173a246c38786cf138e2e8c5ae8f311a1629a46558ddd0f1a078c6f28de11c5a0e3c7b04ddda2222cf42678a4718b635148e38c2f12fa0c742268ea71bba2d747988d0b16ce2e74655924921b6327c66d83ab195a32a490b912e93c733c46b18fef248e47645eb89e2a42f336c1d58cad1962162468284ab0b1e485a655cb3d099e291c62d8d45238e30bc4be9111063a11347538ddd1a162d9c64f897913c2348c90f8cdb075632b465885891a0a364c7f182a1079e32ac65484ab0b1e3a045b18cb51e7a30ec639919d1dca171c2fb8e9094d32cf42678a4718b635148e38c2f12fa444418e844d1d4e37746858b67193e25e44f08d23243e336c1d58cad196216246828d931fc629a415083cf195632a4255858f1d0232d479e8c3b18e628d48ce919b1bb129a659e8a4718b6436c2678d45238e30bc4be9111063a11347538ddd173a398c3878ba31a46336c1d58cad14d232a47c2897d16ce27845b98ba1243e336c1d58e811d062d8c7168ed91e063e842ef89b114be36946d884b903e20a1c8a38cf71abd342e1b5897ca25f3e148728cdb075632b465885891a0a2c048708c7318763f5c8978f3c9957336c1d58cad19523e1459e8a4718b6436c7318db1074a3ccc49b82c31ca632ac7014a698f1a377a6eeccdb075632b459e8b5d181e3774798894519521e3427a83cf1bbd37765d18a55243e189c4c780931d4a49346ee4ea792fa133c59e8a4718b635148e38c2f1746295466d83ab195a2d747538e63193e2cf45238c5b099e35148e38d2321ca336c1d58cad1962162468290db14d232d47a08d0b12fa00442678b3d148e316c6a291c7185e100c53490db1746295469190e519b60eac6568cb10b12341465a8f411e7a46dc61d8d77159e36d40068c8122562cf449b8f32a25744ac7298c1f1f0a3e8c65488e11b59342e79e91b71b6230ec6bb8acf03fa44ac6da8d0b189e03b4437909915693a9e7988627131e3a9c5618e1d028632a2561cc9f167a291c62d84cf1a8a471c69190e519b60eac6568cb10b1234145618f3d192632d48db8acb23b244347f78c7919ca321c00682d31e962cbc7294ac3a22225e461d8ac315a22b3c5318c72958735dc61d8c9f222225e4872921f19b60eac6568cb10b12341464d8f3f15863fbc8db8a631e82409c63991d919f2316400a91ce958735dc61d84cf167a291c62d8d45238e30bc3138a551746263c7538c9f222225e469190e5243e336c1d58cad196216246828c9b1e7e2b0c4be8db5001a32046ea4ac3a36e298c7a0902718e647648868cf921ce316456180151509375659e836b1e66375449b8c1f1ca5327e8888141099e2cf45238c5b193e3512895ce63222225e44be89e119b60eac8954a69967a291c62d84cf1a8a471c69190e5221a29a449b8f3294d32cf48ec8acb148e316c86d8e63222225e44be89e121ca336c1d58cad18f23394643800d05a629a47298fd72255443666d83ab195a)) (q (ReplayFast.packedGroup 6 0x18ac6fb8bd3000e3bdc7184df79b1a026c7124f37a0c62e6c1628f66a23b36c45888b151a363324115897d13be4472718cb0d161219347184ac196222c548d58d1a9c1b2c2458583050aaa383277dca511f0d2afe5868b07157e2b0477d4ce799e22e1c5cb8b911736358c6468ce7248d273658a8b11139934066808b11162a3cdc8318df712fa46a469183ab183e47547a08c6b19e22b547314d0196222c546808d9f1e6e418c6fb8d23075632b44be8cb10b1234145f08d1b16122c2c8f18c17065248147a08cb518d633c47318da5237a255c5458e0b1db61bd489e8ca322d146f660b8b11162a34046cf8f3720c62f848d48d2307562c1c5858db1237a2ec4711816aa3c72c4458a8d011b3e25f427a83e31a36035c6ef4ad59b62387e5d88e1ea3ab2c4458a91ab1a35387e5f08b09160e2c2c0978e251c4613f2902cb11162a46ac68d4e23988e33bc1858e229e6f2c4458a91211a3537de0ec8d011b3e2b2c4468bdd12fa46a41f18b11162a346c46e8d2307562c245838be719ca1a9c7128df7182e016c0978c291e6e36c47318cf118d6324c18a8d6320ba332421982951be546a66808d9f0a4a2c4458a8d1b04f23abc4be4d0192fa2c4458a8d1b141a348c1d58d0116e22c4458a91a920c62dbc9028e631b622c1c5858e1f17c22c2458391d50221387e28b8e1ea3ab3c94712809b1b1948165888b151706481468d91d515aa478a8d4cb11162a448468d51d5a40a33c46358c93199244f45be8d0113c22c4458a8d1b12961b448828d6312d24332680cb11162a346c16f912120c5478e5868b0719e247cc9238c6b18e62ed45ee8c93227a2f8c5d78a9d1a02478a902cb11162a3b6c68d5141800e328c2518dbc96f72c4458a906322822dea4e6c8af131e2732762ccb10b124242501cdf3140637aa803ce631b62401c5d38b6c939b30cc6174e138616384a80ccc9f1296330c5998ee118653b4e6588588a30f35dc31f920895b72c3c58a8c3698b72c0431f8db296a72d4c62d4c119822316a65eccbd18b5291e5238adaa0c3291c8304b7b96f6316a8a5d14b18b54236523908ca1b3436462d513fa27e316a7e4ca471f91418e8318c5aa203440462d50dba1b6316a857ca47215d431e52390c6a13b291c84e504fa09e316a82cd05918b5429e52390a6986f291c61b4d039a06316a617cc2f18b5330e5238cc299f733ec62d4fcb9f96316a6a2cd4518b52cce5238b32a0f7023483d4f9397d22c1421a8f7a94032e9c5005189972e28ec7ac50118bda40443e48df2a0d70f3c7154ba38b8e2e8a621c6530a5e310c8bf4ba3974641aa68ccaa11d6d429629290a4955b40bc64d8fb2a37307f48dc4ae992fa272c66d8e7f16ce31546c39027045222345748aad18e531567d98c551fb53f3662d8fcd1a323244647519d993e1b444be8f3d1a6630ec8ce8d769bf3163c5668df89c7335ac71c9188a06f291c81b4a5598b627845b989c91296133c6178a55247d338e64f89e106d6321262dca470d1a316a7a6cd9f1d79346e5238d1a938f27844e38f4d121e0dac7654b9997322d9c5b989cb138e2e7c7838da7146e338c7a6890f1f26461c7694dc582b647e261fcc3f21252d3e17a8b4e93bb27744548dd89be3134c6d250e79152373291bcc8720cd3a1644687e5196528265048f589f3f3e7c7424b3f97c204bc6fa4a0994123d428dfc6f10ede3af2759cc471d6646fc669849d1c4546768ce8c72a43b0f247095051947222a4828524b93ba1d94925505f8a820a8c6a94ce78c9a22340bb8ce71f69481e3738baf153a2b346c5800d136635645ad92071c7d43965f18a9f16022a6462f4da7993e252c6d350919926327c0a28d0521213c6664f814514622e6c7a94e8b993e252c5198b9511e63a2c5398f589cd729fc5408e6aa1431d8455090a095ff43846394d2395ca442e7558f3296a72d4c5b7897c971f2ecc5d88b46a3cf336c52391211a323aac6488c5b1f9a323a86ec5b71d563cca8f0cd05193e05146498cb523c231f28a4cc9f12964522913cb8b03c2489a64fcb3d148e316c64f8c1513aa437464091e7171e13f48858d2315fe430478c91e7171e13f464f8b3d148e316c8858d232182439466d83ab195a46dc649897d1fae417c5188b5d15a231cc1e48435227a3cc437590fc9e3316546d9510ba1ca479c4be8d6321ba320482f8a31193e275460a8cdb075632b48858b3d126e3cca885ce530286442c65451e7967a291c62d91e71a462cf464f8acf21ba32044ea8c151e6624dc5808e50a3cf327c5ed91e71e3243728f3cacf21ba320464f89d5182a2c046d950dd967a327c5238c5b001a1a9c5c78bdb22012e3e82f8b8f167a327c4ea8c1521ca336c1d58cad19622d746a48d6312fa45747318be121ba479c7988c17243a18ac0978ca91b62185c1f19237167d417e59e8c9f182a43945238cdb075632b465885891a0a316c82f90e71be230ec7eb8f3d159e32d46e2800d220137c664f90e5167a275466d83ab195a37c480c91b7139a3d047038f329be3327c872905f167a275460a8a4718b6348c6f884cf167a291c62d8c2f171e327c8728cdb075632b46588b5d1d8a305c2678b3d148e316c6178143193e439482f8b8f13aa305490f8cdb075632b45ae8d931fc648146788e6319521ec431f83231e6231cc686862713ba) (q (ReplayFast.packedGroup 6 0xeac5888b151a3609e49238bdd159622345f38ce50faa2d0c5d890071e6e3cf461d89cd058a491c5ee8acb111a307c5f38c59002a339c6d48c72a00f401c6b150fd9e6e44f480089cd058a307c79e8c3b12fa2f6456790fd1c1a25f46808d23075632b45888b151a3609e47318ca90f4221a46cf90831b6143f66789247111a2f9c672923d1f7e00346398db5146a25a487e86eb1b3d38364e682c5183e3cdc6808d23075632b45888b151a3609e4706924719e2398c654815b028645b4800913d094636f43ea8cc51d66357c6b88db1180a2e9c5b6516d9c1a2734162924719e2273460f897d1a02348c1d58cad16222c5468d82791cc632a40a190bb1b6240748418d9ea03b056c5508baf245e40743b090f122d938366808d23075632b47068ca91e6e22345658bdd139a307c5f38ce50faa412c64382d308160b6c6138b151622050c87c8e031c9e2a546904e0d9e6e22345658bdd139a307c5f38ce50faa412c1ad8d2b17fa309c5888b151a36252c6788e0d1ac62dec818923c939b3cdc6808d2307562c3458389cd182e2e8c5da8bdd159622345c88ad320961f540b5831f19ca3ae46278bc5176236d466f8db112d220e46cf4b9197222e8c4468acb139a340469183ab195a398c654852f178a321c2058eb29723273460b8b911e6e37c46178d629be32e8c4468acb139a305c6808d23075632b491e8cf11cc632a42978bc50286321c2058df09d67305c1d581431be335c47018db10f1637c25d1c9cd182e2e446808d23075632b45d18ca919e2491c4be8b11162a2d4468d4b91970e2e5c5c88b9b1d652e8e5d1897d16222c5468d8b511e6e273460b815b20962f646018eb3248e2e446788e63174a32e25d1cf371a460eac6568cb1174625f45888b1516a2346a5d1d2471a9230bc69183ab195a32c42c48d05169530be6138b7b16222c5468d894b1dc228cc6198a09185e2e8c664504b97b2412a65ccacf139a305c5888b151a360d746918b0916160c7c44e8c4f197236d46148dfb0c1e36944ab878b1c1527366808d23075632b4658858916222c5468d835d139a340469183ab195a2c245858c2d18ca255c6608baf24ae227465c8e0b0f1632a45d29132a4af31944ab92571bc927366cf89cd174a29447158b8717222e6c89f8eb31a523acc4be8d011a460eac6568b11162a346c13c8aaf1cc632a443490831b612abe4468cf11ac632347068177155e0942694d2471e8233c463e8ca90c9a1e646944eb3a27e340469183ab195a3acc89f8f3702b6412a759cca919e23234923864d111a36f2825cfd51b7a128c800513f9a02348c1d58cad196216243ea831f19ca331478f8c4f1c1a33c46a48ca9159e2cec0ad8bc51e8231f43268e310b5244fa706cc8d248e05dc7184cc199823cdc79e8c3b12ae340469183ab195a400489e8e0d0dea328c92b8d79195231cc6738d6299833cdc5ec8acf12d236d44d98b5b198245a47069000a2a333948b14ce7984e2c4458a8d1b12962dec1e5918898cb2e945288de5185a25f469183ab16222c5468d815b18ca339c731915116222c5488a8d1aa2a336c48a88b511a460eac656904b02b62c1c5ee852f15962f9c75986a899cf30b46f28c65174a3cdc5888b151a360d7467391331c56128c614912d200145465ec8acf12d236d4698915094a3309c5888b151a360d745cb8b7b1c55319679b897d16222c5468d8b71175e44f44ef836b1cfd37965d28d011a460eac6568b11162a346c1ae8cdf1952379479b897d1a02348c1d58cad1952337c5d28c2d12ae44cc5d78bb1200236c40dd8c649bcb36946f2897d174a2c4458a8d1b0c4630cc6178a5106d63e1a6f2cde519ce2ec488a8db0a267309c5888b151a360d746738e2b18522dec6b18bd9159e44cc6da4c2d92fa340469183ab195a2c4458a8d1b0f42404c18b8cdf19522e9c6d28c2d0c4630cc0dd8efb185d30b66788c2716222c5468d835d185a37946148b7b170e2e445cd8ce71ac632349238447159e36d40bb800d19ca34da65dcbd91975319679b897d16222c5468d8aa7227a2dac4ef8e7e9e6f348c1d58cad196216246828d6119263cdc69183ab195a32c42c48c6518fa34046358cf119522b2c6798bff236e2b4c58a895b17ba2ed457281430a5e2c045f386a906b6321c50b8eb71dde102c169895f1e86370279bcd23075632b46498cb10b12341465a8f371a460eac6568d01192631ac678815b19513cde8488c6b19e23cdc6fb8bfb17a6340469183ab195a32a477b80071e3137de79b8d23075632b48db8b11162a2fec68d814520193d0e6e181151e852ffe5888b151a36252c5bd903098cb340469183ab195a31ac6788ca915962f740bb917718ca38c28a2c95b17ba1efc69087d519ca45da679c95b17ba2c24583862b107e38946798be6a27f2a5c89f4f1994622c4458a8d1b028a2c245838f691e32307c831862b1c4944fe4be8a8114fe340469183ab195a32a47318b11162a346c13c8d2902d62d6c75a917d175e2a847b88db1183216541858b6f002244fc7024d2992fa2f4c6808d23075632b46548e6315ca3ccc6948dc51b7a495c6d88b71182e18ac6cf801108f2451277bcbd3161a2c2477b8ca314fe2a043268bff0b522ac45d791f89e6f28c45888b151a36051479b8bd31a02348c1d58cad18d633c46548b09160e) (ReplayFast.packedGroup 6 0x27845b38e831e16440452982c5174a3e8a880cd451a262f6c8804f0b92fa321c6b78b6713c20dac7858cdb075632b465885891a0a327c5b28f891ade336c1d58cad193e292c64f897d2332336c1d58cad196216246828b65190e2d9c4f0836b16c621dc625914b182a400c65a8f3d187631cc54f863f1509452e5ca84cf1a8a452c5d2878d20d5292e6548cf124793e267c48b4b17ae476463c4f8999b60eac6568cb10b12341464f8b6512fa0dac52984cf1ac646dc6548f4123b2400c6a28ba50f1a3e2264bccdb075632b465885891a0a327c6458b4b1e0e46da6b7cc9f19b60eac6568cb10b1234146b78c3b1ac23cf2783c9e116e6327c6c98b9f1e0e28dc64b8a4b06d63caa6b7cc4b1ade050c6398ad10b1e473a6b7cc9f02863e144be8cdb075632b465885891a0a2cf45ae84cf1ade35846458f3d236e2e7c8cc8a3b1aee44b47988a79209e487c67d8a4722ca29548c48d44a25b2a0453f8ca321b644b47888ab09e573cac7c14d6f9f0a25f46438acf23e22b3c5698d13193e2c0466d83ab195a32c42c48d051696358451c8f3d22022efc5ec8ef91aee2a846b7913ca43f278490f8d931fc6413c91f88f50a3a3eac5b58d7d1d1e028c77f8e969f573eac77285ed08a2376c8ef8f56a47f413c5cf89e116e6327c6c9923f1eae3d642288b7d1d0e24b47468e911f2e28aa7d5c13b02023a5e6ed8a7d1ead3a1e4f08b73193e487c6c98fe31dca3a1c7d58e969adb0f245508d8b213e35b434c509f960a2a841e4909e9b73133c6dc8d44a11f327c368908f1a7a3f6a5cecb9d012603c46f74d019a022c4458a8d1b12fa2dac4ef836b1cfd34066808d23075632b465885891a0a326c79f8b11162a346c5868b07180a324c6358cf11cc63cdc4be8b471fea2f8c5508db1171e23bc5858cb5176a463c4e68d011a460eac6568cb10b12341464d8f3f1e6e3afc6398c051ac2324c6358cf11cc62c4458a8d1b12fa3fd46d88b0b196a2b2490f9027171e2d1c7ed894b108a28cc82189cd18e62b244778aa1160e12441438aa51509410e6548a0d16fa28248219059151e367a8c7d18f236d2c2e69183ab195a32c42c48d0519363cfc6808b4711de2e3c550897d19e22c1c5858ac119520a1c7148e2708c53cde5888b151a3625f45b389e106d639fa602c97d1a023cf46bb8b6716222c5468d89e106d639fa8caca911c09463e5eb918e9b3f46546cf504396222c5468d894b1ea241648218d9e939b340469183ab195a32c42c48d05139a35dc79e8d611a0227346bb8f3d22ba348c1d58cad196216246828c9b12fa2c4458a8d1b0da230147ed922d1a923cdc5eb8bcf21213cde79b8d23075632b465885891a0a326c79f8d01139a30145a38fdb12fa27645888b151a361b446ae8d9f01da457451a8a07171e33c45838b0b19de2afc7134cef88c638a4677814f048632a2602cc0512fa27645888b151a362dac73f4c05946a34044e6915d19e2398c69183ab195a32c42c48d05193625f44ec8d771e6e2c4458a8d1b0da22c2c60289d3135a27b48928a0d1bb23f6c6658d0d19521bac2648d9f0a2e0e940918ca118de396a4f6cd011a460eac6568cb10b12341464d89cd180a3cdc79f8b07161627b45a38b8f11de2a8471384631c5127365888b151a3625f41b58d3c9e6f34045888b151a361b4479b8e6319e24574635897d19262734706908f2479383679b8e6319e234046358c9312fa2fd45888b1520ae346a4e6c51b0bee332279bc97d1a460eac6d88b6f13b22c4458a8d1b037639fa913ca3b244d454e5b789d922a534065888b151a361b4469183ab1a023cdc79e8c3b139a418c5f08e0d1c4a056c44686e71512337c9238c731c623cdc79e8c3b1c4a1b9c6398e0d111a491c51c8d0102b6337c5888b15139a418c4be8d1b028a348c1d58b8d1eaa307c70f906c9c6332347188d2b03422c2409782df1b62367c52d90511991389679b8e25175e40048a08f371e7a30ec87e8c7312fa38945d7913d13be2ec45888b15139a418c6808d230756346c31582df19be367c6248db0a283450458450fd9e6e38945d78fbf200138965888b15139a418c79b8f3d1876340469183ab1a363894315812f05be337c6cf8db121fa2c4458a89cd20c6389416f8d9f1c1a31ac5f08f371e7a30ec68d86d117c627ec6649163154e38945688da90d4200540df8ee716b6313c8fc8e0d191a2c4458a89cd20c60b7c6cf8d011a460eac656862b19522f8468d894b247a3d2489c8b3b1ac5458e6c68f41176a2b2c0ec916319ca400a87ed001227a296c7df8c729b1b41446394e2596222c544e6906317c23cdc58480071946385c251916920012c265888b15139a418c5f08b09160e389404d8d8c9c1b2c4458a89cd20c62f846808d23075632b45848b0719e232a4315815b06fe38943538007198a328c7068d23075632b479b8b11162a27348318d0119e232a4315815b16122c1c5f0837f1c4a2ebc8a090009c1b385c54a81431c0527364e682c51c1a43f45d78be3139a307c5da8bdd159622348a88be69c1b491c6788e0d12fa340469183ab195a2c4458a8d1b04f2398c65487a110d2367c8418db0a1fb3cdc80089fd1c1a340469183ab195a32c487e900719e235247318ca90f4221a488e8d9ea00f43f479b9001094644f47068c17139a0b1460f897d1a46))))) (q (q (q (ReplayFast.packedGroup 6 0x9343f28acb12fa08a463f8c872106479c6638d9b05864882670cd0121b609343f28f3b159633246498c6b0b12341464d8fb318e608a463f835b190e34ac6708c2920c2432c58e8d49164a2ca45918c13206239dc63e8a9517a238ba670c24d0b12341464d8fb318e608a48704f4998fe2a5c6e14b1d9a0233246498c6b0b1235246829019182735846644b1f915225f44ec8b1f1826294c56e4b1f99b625f461490b31ef23f1c6479037207a2c8458f8b1d1e92338451c8c3302ca2c3c8178f9f1b263fbc4be90831f8e22a43b290110bda43dc60b86791fd232c46cd8cad198e056c0a1828718d22d34428878b212d3fa66a48fe91ce6491a7cfcd6119912c3e6c98d011fde3d2451c8a3b163a2c845878c2912fa3f1c45481650de240bc7e68c9b21063cfc8818fdb1fc245746bb87651e76352479e8cc3196232d46198cc7202217b487b8b8f1b36050c14390eb0a5e331454d49c9a242336a881cf0b16ce440a7a4cc1319b63d244be8fc7115227644e589c91cfe2e045298fd115ba3e7a609c36b12f9334e69c8cc69e932cf4454897d13b2281a7e3ccdb13b224b45b58fc69ef3436c25691889ce72a845f18aa91596473a554cbdd111a2ed45d78aa917c61f547398e170c9a3de28e7cbb51e353fc67f88b3b1dce473c71f901f8b2a2a3480f4ee78d4200547738b5b23f23d227b8ccdb12fa3cf461d8aa1176623bc7b88f0f17b245f40b5916902ce334c0fe812f217633ac34c8c1314f2336c4be8fd91f9a35ac8f390b31b3640dc2c48bef1a0a427a53cc3ab195a32c42c48d0514f249547148d2717de46ac8318b6524194956678923c94f3336c5508bb311de3dc47878bd922fa05ac8b4816719a633ac60991211a4e33c491e4e2997b223bc5d98aa11ee233ac787917d02d645a40b38cd31c520f349048c7312fa27ec7ec8cc91a0a336c59e8d01176623bc5508f7119d63c3c5ec917d02d645a40b38cd303fa04bc34c8c13213e0eac693912123de42345168d8aa13f336c6808fcd1ad62d4485990371e762d94865909e9f0b3fbc79e8d77175e30ec4fd8cc917b62a846c590b71ada003434c89b318321d842ca8d5916b62a148b48cbd1e9a31cc60b805b0eca22a46f684331b4934665f18a171602346276dcedb19b5487e6618cfb95b630ca8dfcd01160246fc7284a3d947a458256ec9d515b927de66d915f22ba34f46394d6f86ba336a7f7c8dd19b5364e13c8cda93ab107c66d500b81ae336a86dc94b19b543460a28cda9e17084c66d4b3d8da2336a64fcf3d18762a146394cdb99b60eac6568cb10b12341464f8b3d16ba133c5808f0b05a643445b290db1e62402c4ea8d451b263fbc6b789f71b822c9467d4fef9fde336c1d58cad196216246828c9f1ac13fbe4be8d9320163fbc4ea8b3d16ba436c7988cdb075632b465885891a0a327c8688b651e1624bc1698b011e7a30ec90f8cf11a9232a47c28dc116962c945da8cfb15b229e492a8c72a43f327c91e4a7994f228ec90f4d93899e402c4ea8d451fde30a459e8b5d21b63cc466d83ab195a050c31f8d930286402c4ea8b3d16ba436c7988cdb075632b46788ca91b7213d44be4d93a2be31ac6398c9314f225f45b98d932016275459e8b5d21b63cc427a8db89b2732a46b18b9f172e28ec6c98f58a017340459e8b5d21b63cc466d83ab195a32c42c48d05193e43445b28f0b05a62c048058d1b167a2d7486d8f3121a2336c1d58cad23b235bc55e4d1b9b6639442ca8c8b169631ac4be8cf1195213d46dc900314921aa473a90c1126e346a86dccdb075632b465885891a0a327c8688b651e160b4c58090db0f6236cc8ec8b4aa1a33c2c2058cdb075632b465885891a0a327c59e8b5d17fa434479890db0f6235846458f3d18d625f461d8cf11cc6325c66d83ab195a32c464f8b3d16ba434479887b1191631ac86d8f0b05a62c0430b8dcf1a922b3c6d98e5715de3cca64bcca91f0a402c5688acf18e646dc64b919916de35dc6b88db0a1a3434478582d3193e2c0466d83ab195a32c42c48d051ac2322c79e8c6b12fa30ec6788c1519b60eac6568cb10b12341464f8d611e7a30ec4be8c8b145a2b445678c73236e12b49314c15a01632a427a8db9182a36cc31f8f0718e535be60a81991b713c1e51c8a7924c5402e78582d316023e140a18db2a4c7498c4ee50d199b60eac6568c9f099e27547f78d45058a322c6e791b69b2712246c9921f21a1364e244813b193e364c8054f0b99b60eac6568cb10b12341464f8f0b1e0e336c1d58cad196216246828c9f1ade2d946438b4b23b22f7463c4f079aee358479e4d6f9e1635bc4be8c4b1e0e2df45b58b6f1c4e3a0c7eb8fef159e271a7ebcbfd19b60eac6568fd719b60eac6568c9f1472498c4ed8ca90c2e47bc84a8f5493b7327c9318a3919b60eac59e8b5d19e2358c63589db1af6324c798913d21b6404c8664fd798e63f5c67a8a1c9c4f25f45b78b6b16e2336c1d58cad196216246828c9b1e7e45745a38cf11542398c6d888ef1c4d3c1e7858d6f1896336c1d58cad196216246828c9f1e0e3fbc56789c71aee358479e4f0792fa3c1c4f08cdb075632b46588c9f1ac635247eb8ca922ba13d430b8ecb02823a0c7b449c79a2636d27b4cc7314723d547b48b8d138d3a0e3738da89e1725f45b38f0b17fa325c267897d06d6) (ReplayFast.packedGroup 6 0x2dbc5b38b6b198e409c5a3908f1fb62a8447787651eea2b9c6b58ef5096e35b25c1cac712fa278473f8b83223e307c61f91f0947b2e7c6a48a3c96e7185c6c3520b9f9a40640128adaa1a3442c7c98541197935be1268c0a9b2728cc8438c731a7a364c5be8b6b14123f6a843cf3f1d7e369c84388f31f65364e4ec8e7e94073f8473b8d3d18e5436e817903116a93c2e1628b9b23652e767858b9ca44f436c9135153a2a6336a6c6cb3d1b193fbe7f78a02a033340480c50119fde4042505cfef1415462686d91889c73398c6c98e389b5b364c6d64a09a1b62822500cd6f140147de59e91f6a14b364c8524f55a1a23d5283dd07b19b546ce86891b294eb35bc53a50e7967a439a4eecb3d13b940c686d9030a0af415c66d5015a1a240526d2cda51cc52db66c98b6c962f2cf458b4f9da1b63e72770d0db1dc1430e86d90c2a0bb417466d4f8da1a23e327e8cfd119b541866809060a0df41bc66d4c85990a336a757cd931d5d420e6c99082a35746ac66d511fa23e336a5a8cb5119b5445688a8cdaa243448466d4a839a022a0a928d0db24a12c3e680908c9c8f34047234f219e42336a882d0db167a4412618cc3119b5432e68090ca9933326466d4b45968a336a89cd0db2271363e8688d8ea08b411466d4d7b967a35ea914d0db2451485659e9214a45b2cf491651ef967a47ba898cb3d2261449659e9124a3db47b466d4d3d9a7a336a8fad1f519b5341e7318d0719b5471659e91c49f9334047e44a0d941a336a83bd07719b5408659e9020a15f340485750c79a02431a84ecd01213940ce86d9032a19f436c867505ba1b6416a6d1cb3d1b4542ce8598cdaa10b421466d502d9a0240b2853cd01214d421e86d9086a01b43448064c379a0230da4e7d0d11b1d39fe73f8cdaa3873fd466d4e379f0e336a7fdcffb19b52e2e6d88e629b57436c6d54b1b9a022c6a73ccd011cf13bd66808ef49d7b340475e4e759a0239d269fcd011a7d3aee6808eba9e3b340478e4aeb9a022baa686cd0d1cc5358e6548f9e99873404661500f9e16403a6a7cf0b1a9d3a8e7518cda966734045994eb1967a281a6b3d0d11acd34966c98d2494ef3fbc53b4e599b2639627b3d0d11ecd3d6686d8f589eaf436c7ab4d55a1a23d52715cd6f1c553d4686d8f5093ab27542584d159b2634526f9cfef1be537be7858dee9bdb3fbc6f64deb9fde37aa6f3cd931bcd36ee6c98dba9bc735bc6f14ddfa016377a6eccb3d1bb1375e8058dd69ba72cf46e94dcd967a37326e5cb3d1b9536de6c98cb11b36331c6db8b6f06a240dc5398d24a4231f543538e0117962bc2590cd0119b6303c64382d30d520d6c5808db31b822c9477a8b210de2225c4be89ad149234fc0638af724223fc465885891a0a326c6aa8eb1050e3fd466ece631b62358c66e4cbf99b627f465f897c9aab336c4be89e1190e102c6728aa112be39ac6e189fd197f056c73f8b6716d63f6a7f8ccad1662358e1d5853f1ad5336650b8cd8a4233e7c811853f07c62cc4654502399b63e7c7988d6b19c20eac89090229ad32d9c5b58d68a2bb31646688f4989563d22724cd011c9143de6c98b7f16fa3452678cd49248d47ce6188cdaa4972cf49254e639cc63e7e7cf91f319e243dc6398a9f22ba1b9c9088d631fe247cc87b8c7315a232fa7f8ca33248e2b247f886a1002a3e6c5ad8c591aaa1f940bb8a93191a46c45c58b4f1a02436c7998fed1f9238dc7ac4cbf9a0247cc87b8c7322ba1b9c54f8cf11fe21a8400a8d2b16b632fc25191c3222646c45db902d1a7e273c5878f9e939f32345e9897b00ea273a65fc01516b63e7c8f990f718e645743738cf1197e2ebc8fc8b0f19193fc68f990f718e645743738a9f150a38fc2ca889108a62a3465f8be3175e3e2c7b7816b1e362efc5a15211a3e643dc639915d0dce2a7c5668bd91fd632fc5d792111fe13fae6808acd0dce2a7c22991c31fd638fc3ec86a1222640b28aeccdb12fa33c44f0915d06d6321277ec01518b22ed45808efd24162a6287bd0f721b633c45b99247111a45845d789fb18da2f744468baf176a2b1c68c8fb498db358c6358c931992489c646817723f21f546728acb18d93ed60b586a916862a4c7da4b7399b6434459e8d0122c227ec7cf8a3517ea25f467889e116e63e34529836b166e27dc73f8c1f17022df474a8f53007a31ac6e58c93181e33248f58d63211a3fa65678b011b66271c169516192fa33c466d89e106d639fc5b59160a1ef336c7cf897d19e245748f68c6b19252d3e68086e705ea2ed45648bdd169e352c35089bb0fca3adc5818d3e9f3f33c491e4f4d9e9a26ea71bca33227608ac71b51b1977a46c290fcd01243e2d72587d0d11b1d44ee86d913a9fd71b9c7f54e37908a38da7a7d0db1e9e3d5c5cb8ce11e620cbc2958fca955b34048658db2a37f3bf46d94ce19a022ccc5ae4e7793e227d47d94c139a023cec565824d18263cec6138e7719c248846398d01049a3cec56591bf1a02309c7d9824d0fca3cec5658bfd12fa278458c836b15d240dc56d8c7f1c0e432c5569019196d46fe7e6906120061aa46728c87237d39de6b58d01214e09343f28acb17fa25f44f0836b15d231fc64382d320e1304e7e6906120061aa46728c87237d2c7668090a7128a394a8dfc2d31c0e39e449b91bea443364c6808fcd1962)) (q (ReplayFast.packedGroup 6 0x3322842cc1712fa35ac1d59023171600446928f3d18764214664913d201e31cc51d91531ac6487c31584511e9d403e86a87e51fd9353e79e8d77172a25f45b38d4f2052403a811c869025e408a6bcc58f08a635e45ac91d2a41325f49048aa7227a2dac4ef836b1cfd2a3679e8d7712fa2a9c89e8b6b13be27f45ca902914663a2c6d5921ea413482479e8c3b151a31cc820897d13b22e648008d33196247bc6b18b45139e34cc79e8c3b151a31cc8208b450236492c5cc897d23de358c0ad9021241227645fc900119623f6491491f716fe2e1c5be8cf1181e072c9178fd51c721f546628d70939f352492389cf1d6232346078bd31a0e407488183aa968b34cc79e8c3b151a31cc4be8cb1168a352491e52099e7a30ec5468c73208234cc9048b991e7a30ec6998a8d18e6410460f897d204236a47a08cb10b1246dc9138c7d17a640040ad837f245e36347988bbf19c148268f78d629b5325f479e8c3b18e627645298b36a08328ec51c9040977f33c479e8c3b18e62efc8c4c439231236ac012921e9b1b3cf461d8a8d18e634cc6c687651e8246dc51d8f4f1422492a7eacd331e7a30ec5468c7312fa27648008b9902b648bc7ea862b19c22c5c7984bbf9a9235549234a8d973240045468bbf0dce36a2546cb9920022a345cc90010dce2ebc904900117322a7437391fb1fb241145a48f3aa08b0eac5c5897d16de4112904cd63092218ac9048e0106164652546ca8d1ac6461c8f383aaa30f2fe44be8f3d230e0f246d64da99b522b4468c89ba9b5b30643b088ef171636b45b78ce11a0642947984a8d8dce2ebc4be84912176482460c83c906163e1460b8a8d1ab236a2546c7d516862a5454691d3002a33446e18b8107562e2c5b780111a4a34545d38d029f0b12443738e01232b1f546ac8cc5232a474a5a4cc3f20c24382820d1b71e812e666998f3d196216246828d7717323d048db8da716952e66658897d1e7a35dc6998b991a92338c91e4b9996ce28dc8208b9899e32e6c5cb8cf0938f2b3c2ca8c571b653ec67d88bdb22423f327d8d1e7187e442c7da8acf16023ec48f38fb518ad3ec67288db3226224dc28f8fb119793abe6b58eaf198d2bc65f686bb15e13c865d48f20a18f3f6479d91211f9a431c79e897d20ee35dc5ec8b0109ea278461d8acf187e271c1698aad181e18fc6398edb169233247588a39146a3e146808f9f19b62cf4805897d13c227ec6648f3d187635dc9038c731fea056c5d78aa1140e28b46a090b7138e26cc477804f0b2a0b4c5ad8cc722d232a460b91289a03340466d897d184e42345ed8aa11fea3cf46bb8d8b175e42dc00689b311de33945ad8cc7168632c454985891a6e34145a54f859f0a398a927d0cb1e75327e79e8c3b18e62a7c64f51259b361622692cb6f080634928e8c7b116021f3c61f91d11aa632f427e84352181366688587b116021f3c61f8bed0d762bc48e884fd1e4632f261fc3ef22152e7e378876f1979430e4fa90c29bb33f6466490c39e763f248615103a20635ac4be89d9146a3f1c45489d11bb233246498c6b14a60dac8858add07de3cec8308b9f1e76418488583ef16022b3c5ed8c3f159e3cec8308c57226130fe28f855b1b66394449b8ae6973f2e7c51a88a91bb227644e88fc71af630fa5cfcb9f1a9240bc6cc91b719363f6c89282d31946321c927897d13b22ff48d58e7f2122366c5b88dc4a24b2c0455b912516612e7e4548a35173e3f242568fd11eae15246e94ae79f622aaa898c3ef160236cc7288595126e430475e4c579902315a6ecc9d9111e3762881cd6b115225f47e691611ad6440c4ec89d11f8e44c461484450f9a22bc4c78ae7243e32c46478a43147e29846ef8d9b1bce372c663513192fa27646b589d11f9a3de4573913112fa27646b589d11f8e33247e691611ef2363c8178cb515ce440c8478c9b1fb6442c77a8acb19f2321c169840b19ca0b6c354888d176a0b0c580914d0286484c6e18ad919b144c66cd878d0bf244c26e5cb811602050c1438dcb159646fc8ae88609b9733246c38cb51fb63fa48174de796de2e9c6f34ddf9bbe1a744be4ddf8f1a377a898c69d1bbd45365658cb113b243e48a68d9b22622cc26c7c97d22063de484789d913a22b9c7e391611b1e361c7ed8fb51b962e044e48d9a9b972b3c4e382d3196225f44ec8a35229a2cc43c88dca97031c548854fb5a196059404a8c111e7531b61b5911ea2c32e6c16291b29b1f2b3c88587e51ade1aa4672915f001a424a847cfc713b2274461f8bd7179e2f648478fdb16aa363c6c34c3f999240bc6cc8c9b1fb635b65ee8bd321212b9e2c48d05193625f48818fc719923f6c6498c6b1a922b3c5738cf91f1a32d2847cc9b17b23f1c7ed4cf9911a33e477ac24d22152b9e56786a919ca00346da915f82ca025475e49d18eca368a4e9c97d13ee274c4e884ab1b3616246b18cad0756341464d8f3f0452272c8138c7322be39dc6a48c8f14662e546d38fb31d1623cc6d5921e93ef25f42558d9b0b12341464d888d045227dc5738ef512fa27848478e7e9deb25f42558d9b0b12341444689e11cfe2d9c6bb8d611e792b9e6a489e122093dd66398da71f6544164be8f3f111a272c73f8b7d16ce2dac81391051fb5423e5eb8ac712fa12ac6cd85891ac632b41d58d0519363cfc44689cb16e2) (ReplayFast.packedGroup 6 0x2a843b08acb0fca43ea5b2cb6515421d848388ca71ee528365b58e7e9b33416c65683ab12fa2f848e18d99198d43863738fd920b632b41d58c8f1e7625f48538eab21c20dac60f83ef223e2e946704eb1a0b63cf461d8eb118e632b41d591e71fb23cec580897d20c2283461f8ad117c22fb4097863f205528366638b6f14193ac682d8cad07562c044be89e11db6454c1218cc9227a331c7588be3145a28ec51c8a35205e2a848f38b4b17da04bc8e78aa899e328d47ec905b195a0eac6478f8d19e2462492351d3a0b63cf461d91d31a7a31ca8c4d1891a9134f665683ab22160b0c7ec8c8f12fa3cf41b58d3d1aee056c8fa8ce10b6e18ac6518f3d12fa32b41d5836b1a7a35dc7ec8c8f221647d46708f3b215e4842651cdbf227a38242058ca31c0148463158be10b6e056c1618e09198a48428fad1f51e7a25f41b58d3d1aee056c1618fd9195a0eac6478cd11c0632bc668815b05863f64647897d0f42422c67085b7194a417c5554e039ad6440c0a18e03233a33828fac861041a3cf44be836b1a7a35dc0ad82c31fb232b41d58f3b174a31b460f91f51c8e030c72090a7128a2c7449b8b1b086a3852720ccad075625f47ec8d6b22062c648418b1f1c81391e4be8ba518da307c70451f5995a0eac3d088691ad6420c6634e038b6e18ac701508b974a31b460f89451c053a8e5298ba90c4e3a8a808cb190126487c4579010a3a725f482d8cad0756442c1b58f3d23a635dc4f08c849d5f32b41d58c1708f6159475751d3a3a6163c84551d38b1e400422991d31af200543d08b5b23e9467658f8b192106390681b8ced198d38065d78be10c563802722ce45157639028facf3d187632b41d5913d1b7e31cc2c78d6b20023f64647897d20f635dc2518dbd10d218ac663908319c136fe6b58fc712f9489e8818c72a4132e94636505b9fb2416c64783ab24123cf461d897d244e35dc83b8d63095636fc798887523ea25f479e92271aee41dc6b19209196230ec5538aa1233a2f8c723519d98e646748b851f5a00244f48fa8c7315922a7c229917f1cba1a844dd80151dd6311c7238c5919122ef463c8b8b183e44526dfd20912fa3cf49138d7720ee358c2558b671fb2416c6478cb10b1230ec7308d33200203c45f18aa11b7e25f44e891709b7f31cc2488dbf17822f0c5c38bd11bde0eac60b898d01f236945c5878b050e23bc7028cc521d537be6f784f1191a31f46a48da7191545c664c8d492479489e7ec905b191e0eac9048bb51962162479e8c3b12fa22349139209111a2f747ec905b191e0eac79e8c3b12fa45c463991b91e7a30ec904917118e622345ee8fd920b6323c1d5897d245e400489e9199186246da8dccd6322a63b6c5c591b92279489e7988e611a66400486a8c7313a21d9464591b71476489c92591c5242a31f45f98d631a1a19340bb81151cd22b2c68c505ba4123cf482d8f6f12fa39244be8cb11e7a30ec8f692090956416c43a8bf51592327c54187e519212a0e5648a82a3db31cc8f68c991a9248f2724d0771ac53dbe6bb8bdd111a3dbc9179001094639227b7cd6312fa3b6c506913d16e22f8c550876115962c048e78f6ea2e322345ee82f515922a7c8b88d4b0d4200545498f9b16b646c45a74e478956391a4e8c97d13c23f1c45489d11991416e6d1905a9ff71d9451d8ffb2496487c508832f1ead368e9048e61200234cc4be89e11962162479e8c3b1b464824730900115422f8c6998cb10b123cf44be90d51aee2d9c83b8d631b7e2f445ef8ce1173a13c463e8c8d19162a346a44da398e61d944548da3191646dc64c8ffb1aee2ebc621921f182e0cbc8084dbf89222b241148bb51b7e2a445478d370d520d6c6438a1708163adc581865515da34fa6dfc491159208a46df90d7037e2edc3f28aeaa1ab2b241148aa117ba2ebc86a8a93151e3ef2730cbb51cc225f44e58f3d18762a9c89e8fc720f631cc6bb90271592114c54f8fd31c7e1a84889902ca0b7482482d91b713fa403c8728d6319164004550919d15962ebc5ee8bb51e9a2f8c50b8eb7009e3e2a7a6c6a91a863fb2872d00f1e7a30ec6398d3323de28d4645500fa0023cf48078d77159208a44be90771ac643945478f4d176a34627a6c6a918fe06047f650e595922ed487249fd976a3cf44fe82291592114c7a68ac9045225f483b8d6322fe2a0c3f28fec9e9b35dc7e98f4c93fb27f479e8c3b12fa31cc82b8d6b07564666645897d154e44f45ee8edb1a0e358a82dd2091e7a30ec4be905b241232c42c48f3d187646649048c171ad60eac79e8c3b12fa353c8118b8b002242147a78c73201e44f45d68b6c9a9f305c6a75199a33228bc9048f3d187625f4553913d226e47cc6394a2f9a6640045d78c43201e31ca82dd05b154e44f4517905b13fa3cf461d897d2052305c82d8bb504522b242298d4f1fa63d32814cc7320ae3d3c8424a2fa33244dc8f98c729e9b2a7c71f91131e99416e79e8c3b2002416c60b8a2f182e353c7a79084945f31cc8078d4ea0b740046998f3d187646648078c731e9e28ec64591ef20b6358c6148d951fd9310e4468bdd244e31f432681771c2e1f546728acb1a6d44de5648a9f226d466679e8c3b12fa35dc546919920ee31cc6b1865315921244297917f1886005454b8a2e951b3cf46bb8a8d1b4e34ca7a7c3cb0872))) (q (q (ReplayFast.packedGroup 6 0x16246cd828713e23cfc73b8fe1171e31cc81988691f09488665b91d3220634142c490d91ad630a47da902f1ef2309c58c897d1cee31cc8858b512442397a881d1d31ac2474c58c8c9b1cee298486c8fb51f62440c63991b3196a274c6088ef5176a2b445f28b050c7e2a7c7828f1b151e114c63f8e6b1a321aa2608cc11164a370677a8ad1160218fc54f8dc11dfa0b4c62f8c87151e31fa8d9cb9b058a46ca770d1d31dc23d9c8178cb49633474c6478f3b20c23f3486c8d6b1632487c56d8fb518523ec48538af3172e3de480c8d611a0a16246588d9b1702050c53d91d31e7641847e690d91ad62c6456d8af320323584682858918523de47da8c8f243e429c81b8b0517ca442c901901120f6304a901cfb11b362e0479f920315962ed40a18bc4a4073afc9014a7b9f3a28dc867913b141208ac0ae853b14f63f6c5aa8a0118aa2f4c6694af39926474c7da8f3b20c23f3464790d91ad62c6490f90a7206e2c145f28fb118d640bc6a48d611b362e040a18f67196a2ed4565910b15e62be45e2c95b178a1aa4643840b05a6370457b8cd91b852be679f8d6b1d7e440c901d22118e52bce6478d6b202241ec8818c129ecf2e6c51882c51ecd429e64d8cb71dc240ba86cd0d9214e3cea7d8cfb107c635ac57990d924052bce5798c3f15f12bce5798d050b1232c47d881e31662303c6048b01190215d42ad900315e634142c48cb11f62078c59883e31ad63c8c73c885d207e1aec8f34c099ca6031c885500395e634142c48cb1198e470c4be4fb195e63ec48178d050b1232c48018c8f1812324490f90f521ee400c57c8c91206e2fa487a8c8f243e302461f920316022bcc81c8fb1205e34142c48cb1195a3dfc27e85f31f213dfe59f85f321823dfc2ad8f0f19d6442c0cc8ab71f822cc460b88990ebe2d346f98fef043e0a540ae8fdb16e6375a87bccc7119e149423c90f71b7629dc6f58a0b13d608ac53e80e91ea229645108a1f09f627544eb89f8992330246488af31a0a16246588c0920de331c8018a6b15562be461f920316021aec885893720be320c56f4c919d4635aa604d0031e762bcc7d8902f1f9243d45358aab1e762bcc7d8902f1f9235ac57c8c3f24062c046478d050b123024648893715be2184657905f182e36da87acd6b2006323c81b8c9114922be45f48c3f24062c0460487b121ea10d474c8f931dd22aec78a8c811e2e2adc56f8ad715ea1e6c8e691d095f344847e652039e7641848908fcca00725f44f084f514a62b7281cd1e722162b2c5cf903923ce2b2c88588b3190e400a81cc2d3207244c43545039959622cc81c8af924052bce4be91d315e646ac65a8acb22162e7c61d86a9190e0b4c8984c3ba3a62bcc8d58cb515963bd48014af3a2423f325d6d13916a936de35d8db712f934565b781bb175a34525f3cbe715e634da736ca7f150239b279ec8a3202927667698f3e96cf470c6634dab972a23cc6d551c1996216246828c9b1e7d493e65683ab249e2c648419209206e331c60f91c09da73b4c64d4cd799ae3822649cc9323a7474c56791d316ce25f44ec8f3d18763fac6398fc719921d947ec904b1fb22d9c8e98bd912fa276479e8c3b1fd631cc7e3913d175e33243b28a871c32305c45490e7142637b2825d04b182e22a46f68a131b993b4e7698d049bdb474c5b3897d13b23cf461d8feb18e63f1c89e8aa1175e33243b28df31bda30a460c90b69fb3474c5b38bd912fa276479e8c3b1fd631cc7e3913d1fb205ac18f8c4f1b164834587900922fa2aac1d5908317153fae8e98b671fd62cec5b386e723a62b345ec8baf153a38fc80f8a849fd73fac8004b3b96ce1b9c8e98acd17b206fc627920d167634cc8008baf1dcd34ce8e98feb16cd27665b391d313b234cc0df915f189e32ea699c9d923a62b346bb49d9a3a62d9c5ec8f3d187625f47ec8c7313b2400469983ab1e76323c8638d6b213a2b3c6da8d311366358c5ad9169182e07f46638bc91a4a40f25e4d1d31fb23cec5b38acf213a2ebc5e48aaa9a6732b45b38f3d187631cc4ec90011a66474c4be8aa71ac6454c8f78b8b146a3dc2692c0111a492a9e5b38f3d187631cc4ec900112fa42ec8e18b8a93b325f44ec8aa7227a0dac506505b998e358a6bbca9f0c7e2a128afc9bb22be474a5b3cf3d16ce35da808c0f120212d9e4be8b6713c20dac73f4d3182b6474c84e87a11b6a34c482551d392fa0dac8e9897d1e7a35dc5b389e11cfd474e8e98fd920b632b41d58c8f1e7625f47588d9b21c235ac6df86e71696398465683ab16a22d246704e619cc225f482e8dd89cc335247309246969736fc373897d20b632b41d590e11ad63f646478f3b1cc22d2c5a88b4919c12d2e8e98eb11b3616246828b4a9cc3398486a90009b7f416c65683ab1fb2323c8708d6b23a63ac46cd8f3d187631cc6df910319923fec6a4923ca1c33f6482d8cad0756323c4be90e1223e2f849048ce0a23f438482d8cad07563f6479d8c8f214e25f4648836b223e44545d28ba9198e338481b8af1160a288a870c97d20b632b41d5836b1e7a30ec8708c731fb2323c6cc8ce11f1a307c79d90a723a63ac46cd85891a0a2784506913d175e2d944be89e120b632b41d5836b141a3f646478c911fb2416c65683ab191e36646708f3d1876438463991d31d62366c664913d19e2) (ReplayFast.packedGroup 6 0x3a141618cd6a0ef41dc76d8b469e7f28cc65885891a0a326c79f8d691d7e31c46d589df1d163f2a6aaccb10b12341465a4a31946235545bf8c6d12f932164be89e106d632124ecccad13b1470665691c09da732b47698c709d8b474c6568ec4a3c347848e95091a122474a649d015192546de65691b719252e2e7d88b8a996332b46584cb5996a474a6b1ccad1ac531f663e8c929ac335848e94be9995a474c65885891a0a32d25aecb5d1e6132fe78e800c970732b44be8b83197e27845878c1f196216246828c9b1e7e46ac1b58be89ecf32b48e98cb10b123d9a5f4cd63190a050c7f48b4716d639fa59fcbed167d354e6fa8d5317d22fac75e85411e3932fe5c18c1f197e2b1c5eb8c7919ca2c3c8494cd98caa33625c1ccad23a632c42c48f67166e2e0a7b3cd051ac12cde518897d13c20dac5298b369deb1df403a8e2e9b3731c46394b83997e2c3c4be836b1705424e0069092997f32b48e98cb10b12341465a4cad995a3ec61d591d31f6232fc6cd85891a0a3bd47b38cb4997f474c65f8ef5147e32d468285891962442c6b58b8102862c047da897d1abe0b940618ca71b66395472f8acf126e40bc65e8ba7243a2fbc6634d5f92fa357c1438b66997f28fc77a8cbf1b0e40d479d8cc318d632047354c6ba3a628fc8858b8102862c046358fb51f9a3bd46d98e55159e24dc7ce8c32997f474c51f8ef51cbe32d468285891962361c8858d6b1702050c5808c6b1f6a25f416189e106d632fc70480c3194e36cc72a8acf15a224dc8178cbd20322e9c79d8cc719da280a7bdc5f31ef528fe6358fcd16a225f27b3d1d318d63f347b38d60974f31ac7e68ba7147e3cec6479019241641bc81e4d6b9492474c77a8d6b1cbe31ac7e68b5112f935ae8e98c171702050c6358fcd1dea35ac6358fcd1dea30746c38b5112f930768e98a53183a2e046358fb51f9a3bd47b38cb51a0a1624658897d13c20dac859922715ba163c6c082b11fe135ae6b584b9074a2e1c6478b53198e32c42c48d0522c232d25c3d1d322162c046358fb51dea2d745c38b4d18d63f345d282c514ea38ac90f8a711c6e0dac4be4b4d996a2d340068c811b6639545678937203240ba5a6d1d316ba31ac77a8cb51a0a16246588cad198e2d3481d902f2032482c8378adaa0772d745c3903b18d63f345d28fb5159e2d545678fb5179e362a5aacb550e42378c7098a73206e3a645e18d8a970f474c5808c6b1f6a3f3477a8b87172e2e6c65a902f159e2ab41698d131b1542ce8e98ef518d63f347b38cb51a0a162465890b3191e493c770921e98d7324c6358fb1172a416c6b58c3f1a9246dc6cd8afb0aca331c23c8c171a2a25f261fcc3f23a6324c8858fb121ba366c2c48d051ac23bd465a8bdb1f6a2c0456789c7165e44c486082d3197a344c79e8f4a965f474c5678b011f6243746cd85891a0a358464d8bdb1f6a416c34c851f0ab63d2c6d98c5b1ca2489c5978ae6a1bb43747da8b010286315c83a50dd97b63ed486e8a43000e344c7da8acf1b15416e649905b172a31ac7d891d11b3635245ed910b160230fc3d88b13159e368465e51d1a1ba416c8858fb51602474282dc97d1f62470c82d4b95972a3ec4868905b238625f2868cb95187e2c047da910b23a347448688af519022b7a82dc6bb08f6416a5cacfb1172a326c68285891b3632c457d8eaf12f92e565ca8ad11f6a30fc62d82d3189635da5cacd6b172a3f2479d8e770d5a31cc51d89dc972b35ac61f8fb5172a35ac4fa90c3166a323c8678ea3243d2e565ca8f59095a08ac0ae8fb318aa2bfa7acd1d31dea3d6451b8a331cbd2e568e98fb11dea2e4c65a8d050b12366c5ca897d20ba3f6c3158afaa19f474c77a90cf1cbd335666a8e6c9deb2b2c77a8fb516de41c41698c8712fa0dac72990b522152dbe64991d31ad62dbc5da8c6b1f623ed477a8ef916022b2c5f28acb1dea3be47da8b6f1f6234142c48d9b21f20b4c643906721da32dc5d68bd1232613348854be5993635845f28f4919262b2c7d89139177a2b2c7da90f921da48dc1694bbd9b36162463e8bd118f13d266a48d9b21f2050c2ad886119a231e47a48bbd19b12f965658b011f6a2ed43548c87142e0b4c7288db302be3adc8858be5126e3af2876d0ed16ba3ed46ca8eaaa1db323c4be836b14053be677c8ac91f6a2ed458090ed177a31e277ccac91f6a321c1698ef518b5489e73b9226a1db2a7c31f8ef921d92dbe5b7910b17ae2b1c7da8ef51c0e31e25b7ccbd22162f5c5638fb516023bd449b8e5105a6344c6c54a43a216354c6fa854117d232f251fca3f14862dbc0088e589ca73ec44fb4e139a2a25f257dd10b21ba3ed45808143162632f45f48afb02861a9c27e8c81198a384c7298af71bfd2bee6a98afb15ea394c2ad88611c2641ca5d6cbad205d3ed66148fb521b22c645cf8fcd14c22c6486c8d6b1f6a30a47d891031a0a40bc2c48f791b362e0491090db24a23f848d9814315962f448bb89d31f9e34e47e28c72a36746cc6c34a619ad63ec45308c9b224a2e048858c9b196e341486d858919623c2c6c38143147e29045658bd1099a302c6438b2108162a6c6f55125a24a3412530d1d314a6442c5308a45147e27d44f88d6b12fa39dc84189e116a20dac66389d5196222a466e858918e62ba40638d051b8232d27f0cfb11a0a)) (q (ReplayFast.packedGroup 6 0x470c5c54f25972628dc5ee87d502d60c7c7928d53183e3d525fecb8317fa2ebc8fc8ec4946f2f7451b8d4297272f745c98d4297fb2ff45eeccb10b122f746828cb497bb2e0c5ee8ac9176a2a8468c863f13762a125eec97d196216246828c9b1ac2411c5c1888d17ba2ebc5da8acb1a3205ac354915b15262d0a823c9fb1a8632c42c4904719323afc7ed922d18e532666a189fb19323dd26a1cd43236e25f45ed8b83184e42ec5c5897d16a2445460f8b0f1fd12f6e8d58d62984f25f46138b8312fa2f6c5638df9137645f48e18b8a958f2b1c4fd8b83196216244f090471ece341464d91c317162d446428ce11d7e3f6c58b8acf02863cc41d290a0984f46ac6b14bdb970625f45ed8c271ece470c5c58bb311de2fb414385651c4204447928df5183e28c2613cc27161d2b1e5a88b0e9a87350c8db8ac717ae2c0c3f28b83176a34643548d6e96072e0c5818d63158e2ed48908d1903b247c26a1ccb10b12341465a4b0397062f8c5eb8ac7176a2a845818d430d52285c66c8eb711224642581cb0317ae2b1c65f8f3315a6432c6c54f33958e3ccc75d883f23e31aa48f85121a2423cce5998f3296072e0c5f18aa1176a2b1c581802923e21aa450b8eb693f727ec5c14be397c62e0e5c18be916a225f25f4cbe91706424c6cd8c2919f636547994d9b97d2366c8498cb10b122a7c6ab8d051ac1366e5f48b832126366c6148cfb1e6636566ca91211ac5366e5f490931706309c658858912fa44846b18d9b1a0a276464d8d612032421c5ee92129b37366c5c1897d2412307c1b58be9224227dc6b18acb212632c42c4903118fa34148e08bd11936421c832905d228a2d7267dc02502fe33ea6cdccb10b1234146b0505d970641747bc8d9a9aaf08a45648cb10b1240c463e8bd102ee355c69b845319a92bbe5778ebaa1272fa48db90931706432c569d1211ac62b1c5698bb512fa48248418c1f171647c414386a9142e292492c91909493292475d5093958e2e0c4be90932412339460f91f0a19725a48658b5c99f733ec6614fe982863fa25c1ccb10b1234146b08cb1170628f47428c7f1e7e30a45c98a371ea225f44f08fd1129e403263fcb83236d3cfe65885891a0a358479f8e8518fe25f48d58d630b1e2ea479f8e8512fa46ac6b189e118fe28dc6588b83147a3f442c48ffd23c2307c3158be10b1e2a0453f8d791cd639b475a8cc51e4a05ac7048df5152a2f2c70c51e192fa46ac6b1862b17c22ff48f0911514a619345c58bb11c313ff6742897d190a31fc6588f3f0b12341464d89d91ffa2d1c229905d1ace307c4be91ab1ac6163c6c04ba9975231b460f8ad118b63efc6404ba992fa46ac6b1858f190a32c42c48d05193627647fe8b4708a641746b38c1f1b0132066408e6a98db46ac6b1911518da2e2c5d48ced1a05359e229897d2356358c2c78a3717262ff46b391e1222a2fec1cb8b8b0922391435089bb002a3bac7788c4719a20b0c6448fec9e7f3d9c7428c7f12fa3cfc4be8e8518fe28dc6588b83147a27842c48b6b17c246ac1b58fd11ac618ac0ad8ff31926385c5b88e7e9e7f2ccc79f91ab1e66358c0ad8715196216244be8bfd028642448e18bd31a722e2a79fc9d91e7e31cc6428c31168d324e65885890c9a324a7f9d1ab1ac618ac5f087d502d60c7c7928a53183e354a529c31f1e4a05ac62391ab1ac618ac529836b146e2e4c5fe8d6723c2253c7f9913b1fda3ec466d8e631f0e3fdc5c48d471b612dae4be89d913c20dac6428e7f16d62d1a5eac64d17aa18ac0ad8a491b7a05ac18f8f1f1dea3aea63fcb83236d3a167428c29170632c42c48a7f150231fc68291b717be2b241148d61206231f45e881771a6e1aa462c8eb5002a114c62f4bdf97062f7c8db8cb10b1234146a28ce112fa30a46b08a33206247cc63e8bdd02ee1934830835b1a562c8c8318c33112e04147988f5720ba12b47698c7296472c8c5948e2ea0c32b2c8ad4bdf985232c42c48bdf236e34148308ac9045235848188c7d02ee381c69b5061a36e25f483087cf16ba41747698d7b18e5421e8438c73186232645a34c7f996216246828cb49d0b3a14658858918fe2a7c4be8d5517be2b241148c5d1ac629246438e3f18f22f9c60f8f1d222a31b47908b8b171230dc5828f7a990f2f7c64388b31e65321e5648c79190e0b4c62d4d55996216246828cb498ff2ccc6828cb51e661f941268229159231fc64382d318b538fe5408a7f0d52316475a801508a638fa703c22915922a7c5408a7f0d52316475a801508a638fa62ecac917be317441f845319aa31e2742c97d196216247428cb10b12381c5248b831aaa25f48db9077196216244be8b83236e341464d836b149235545ef84ab107e34fc7e490311b2631f4315817719ae39d46594d3f9aaa365479950779ac641dc60f88b3222a31b47908b8b17123ccc61b8b050be634fc7c0507792fa27844ec907706d632c42c48d05193644145ef906509462cfc8e18b8a9c0f34146b04e859666341465a8d6123e63ccc1268b331e662f747428c8705a62b2c5808e071ca224dc83151f393b22e0c8db8f3f18e632648f98b46967f2cfc0978bb12402001a7e4cfc91b2a20fc2558bdf1d763fb435482e508f632cc54b8e08a0cb32c42c48d05193639ac83291db19ca45247448c7c9ceb321c73a4cd78956) (q (ReplayFast.packedGroup 3 0x341464d904717ba25f45f0815b2356358a5f0cb8317c22ebc550897d17fa47ec0b58f2517163e2c60b8c191a2928de51b8b931a862f8c5c189fb16022a844be8cb10b12341464d9031141231f47d98bf515a235dc00a8a9916b62f1c6718fdb18aa47e27d9c9fb172628dc6a18bdd12fa32c42c48d05193628247d99047235631cc6838d6d23a5341e6b18fb11a0d2d765c18be318522c045508b5d15a218fc6bb89bb037e2edc6538c5b15de395a5aecb83185225f465885891a0a326c8238b5d146e2e4c6a18bdd12fa32c42c48d051936411c89c832f227611142958c7d18023f2c5ea91ab1ac52d765ae90cd03fa) (ReplayFast.packedGroup 1 0x5c18cb10b1234146b04b839706350c5508a3718522d7467d8b3319362b4431f8a8517062f8c55089bb037e2edc65391311d75326e4be8cb10b12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2040000002000040040050000008000000460000020040400000400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2040000002000040040050000008000000460000020040400000400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j15.mpr trivial)
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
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
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b120 : plus l z d 120 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
  exact peel_all [8,34,58,66,77,101,102,106,135,160,162,174,186,205,234,241] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b38,b50,b51,b53,b67,b80,b81,b87,b93,b102,b117,b120]) rfl
