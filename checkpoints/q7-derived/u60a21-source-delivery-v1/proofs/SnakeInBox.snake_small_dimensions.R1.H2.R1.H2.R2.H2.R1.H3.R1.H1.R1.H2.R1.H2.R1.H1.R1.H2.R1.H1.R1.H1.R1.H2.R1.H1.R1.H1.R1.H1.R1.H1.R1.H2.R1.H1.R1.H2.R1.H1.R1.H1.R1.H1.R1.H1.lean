import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 467671458581)) (leaf 69826572574767)) (.fork (.fork (leaf 119307280507017) (leaf 113810124972175)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 123710025179345)) (leaf 4276521)) (.fork (leaf 4325729) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 931005867666333557035696324664)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 42686259806) (leaf 33538661785629)) (leaf 57730333745161))) (.fork (.fork (.fork (leaf 42145980485) (leaf 127005338443943)) (leaf 103915996749877)) (.fork (leaf 16079734143533146123) (leaf 4334095))))) (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 1138976170883411369896697168012)) (leaf 54303183)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 737863646672391243276268879882)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 58384671)) (leaf 105015105904687)) (.fork (leaf 123709085556881) (leaf 4571551)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 55531042054213)) (leaf 1143928535060736335292688089166)) (.fork (leaf 64328477483107) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 55040553)) (leaf 470758843163)) (.fork (leaf 4473315) (leaf 4440499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 136905775440055)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 53762445)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 438945358537)) (leaf 822024830477183337389646970892)) (.fork (leaf 1005271995260933923337441165334) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 62129856716879)) (leaf 52822711)) (.fork (.fork (leaf 53795217) (leaf 95115071037483)) (leaf 53746059))) (.fork (.fork (.fork (leaf 4587983) (leaf 4571571)) (leaf 69823350956087)) (.fork (leaf 48856629288) (leaf 141304358985967))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 4391293)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 92918464454791) (leaf 56515293)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 106115691323567)) (leaf 56892171)) (.fork (leaf 18143888236565) (leaf 136905775554793)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 40266702889)) (leaf 439079592649)) (.fork (leaf 14844279480323) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 53025075)) (leaf 58384669)) (.fork (leaf 123710025212113) (leaf 4473299))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [87, 88, 95, 96] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 460154348287)) (leaf 141303956300021)) (.fork (.fork (leaf 4440533) (leaf 61027123585063)) (leaf 5218911))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 61027123585067)) (leaf 131407277777123)) (.fork (leaf 53332690018391) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 85214097530899)) (leaf 124808194449539)) (.fork (.fork (leaf 131403384971431) (leaf 112705378295877)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4325659) (leaf 136904835915945)) (leaf 53332287332425)) (.fork (leaf 101716972740661) (leaf 5014111))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 4292929)) (leaf 4227353)) (.fork (.fork (leaf 4243837) (leaf 118207768879239)) (leaf 55024167))) (.fork (.fork (.fork (leaf 53598585) (leaf 625)) (leaf 53942691)) (.fork (leaf 95117218521101) (leaf 62129856700463)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 139105067032699)) (leaf 69827243532351)) (.fork (leaf 58384725) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 97318389293101)) (leaf 14844816416771)) (.fork (leaf 4432411) (leaf 47782756376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 455858856691)) (leaf 141304358772929)) (.fork (.fork (leaf 120407060602907) (leaf 120406926254107)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4243741)) (leaf 461765157637)) (.fork (leaf 136904298930329) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 708149458509379421723259224078)) (leaf 4588031)) (.fork (leaf 68725718556701) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 70926084202601)) (leaf 69827243728959)) (.fork (leaf 4555177) (leaf 440556167885))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 67627683438643)) (leaf 52229017165851)) (.fork (.fork (leaf 123709622509781) (leaf 105015105872015)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4489723) (leaf 673482905652448238364382052364)) (leaf 1049843277800734667185996464168)) (.fork (leaf 100617059360903) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4440477)) (leaf 955748349207967563039883952259)) (.fork (leaf 57105189) (leaf 4522487))) (.fork (.fork (.fork (leaf 4538769) (leaf 86322064891931)) (leaf 41877512257)) (.fork (leaf 635) (leaf 4972590))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 136905775325399)) (leaf 80814775779332)) (.fork (.fork (leaf 35738356211743) (leaf 140204310323383)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 57990033)) (leaf 1158785629363639204299945443412)) (.fork (leaf 44535523123217) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 478275953455)) (leaf 4227413)) (.fork (.fork (leaf 44535388905489) (leaf 103916265447477)) (leaf 681))) (.fork (.fork (.fork (leaf 57285435) (leaf 96211495673871)) (leaf 18144022437905)) (.fork (leaf 53959077) (leaf 120406925860891))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4342045)) (leaf 58186665)) (.fork (.fork (leaf 58384665) (leaf 141304224768237)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 43435608825863)) (leaf 101717107974313)) (.fork (leaf 4588027) (leaf 1267728283084220669928156954752)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 1049828770395719859609753681960)) (leaf 58006419)) (.fork (leaf 4292907) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 4538779) (leaf 1049843277800703140339202981928)) (leaf 4227357)) (.fork (leaf 138003407855771) (leaf 4505987))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 122610110881991)) (leaf 4309361)) (.fork (.fork (leaf 107211712913411) (leaf 22541666164741)) (leaf 4522391))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 67626072694811)) (leaf 141304224555201)) (.fork (leaf 439213826761) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 39058595863)) (leaf 4522397)) (.fork (.fork (leaf 136905641205941) (leaf 4473257)) (leaf 4555265))) (.fork (.fork (.fork (leaf 476933612333) (leaf 141303956119769)) (leaf 473980461859)) (.fork (leaf 4497955) (leaf 4456855))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 42280214599)) (leaf 68725718556749)) (.fork (.fork (leaf 469013799703) (leaf 54499815)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 54696447) (leaf 53332287299657)) (leaf 990414901474535384244131266576)) (.fork (leaf 35738356228129) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 35736342749209)) (leaf 40134925950983)) (.fork (leaf 53008689) (leaf 54483429))) (.fork (.fork (.fork (leaf 4391269) (leaf 12644987756547)) (leaf 4268551)) (.fork (leaf 69827243729007) (leaf 116008879808643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 96216999387271)) (leaf 55401045)) (.fork (.fork (leaf 17043571204103) (leaf 43433863536647)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 467537224469) (leaf 53286355050)) (leaf 629)) (.fork (leaf 693292364427837485998026178580) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 43891023967)) (leaf 53332690001951)) (.fork (.fork (leaf 4276505) (leaf 4276581)) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 56367819) (leaf 30239724216359)) (leaf 56138415)) (.fork (leaf 56908557) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 137997233135739)) (leaf 645)) (.fork (.fork (leaf 453979579121) (leaf 4292941)) (leaf 172))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 53328528744465)) (leaf 99513654485013)) (.fork (leaf 4407711) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 50064736314)) (leaf 1084509830362490931464203714614)) (.fork (leaf 4522451) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 58384741) (leaf 4440501)) (leaf 4522465)) (.fork (leaf 101716973658265) (leaf 1247918824308831417896466317432))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 42951385169)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 47380054034)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 4538849)) (leaf 931005867666333555936184696888)) (.fork (leaf 464449839883) (leaf 437737251523)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 466060649233)) (leaf 45501833335)) (.fork (leaf 34636696870935) (leaf 4374825))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 1109271653573455062323789299776)) (leaf 5218380)) (.fork (leaf 47830836371463) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4374811)) (leaf 4391267)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 136904835899561)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 51809779796) (leaf 445120127705)) (leaf 4325755)) (.fork (leaf 53332287348809) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 1163730740281207899548793618518)) (leaf 4407743)) (.fork (leaf 4407767) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 106115557138605)) (leaf 121510062301261)) (.fork (leaf 68727329169461) (leaf 53328528793617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 48933972287513)) (leaf 56531679)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 123710025113807)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 452503003883) (leaf 62127843434573)) (leaf 130304007577645)) (.fork (leaf 443643552467) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 4456951)) (leaf 58384717)) (.fork (.fork (leaf 444985893593) (leaf 473711993635)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 105015105904783)) (leaf 123709890928845)) (.fork (leaf 655) (leaf 57252663))))) (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 68725987057749)) (leaf 53331750395977)) (.fork (.fork (leaf 4276601) (leaf 836910939368709853920291733522)) (leaf 4538755))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4440571)) (leaf 85214231765019)) (.fork (leaf 136905641238745) (leaf 13745036271623)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 451026428647)) (leaf 53331750412361)) (.fork (leaf 127008828317795) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 137996964618331)) (leaf 106114751766697)) (.fork (leaf 101716973494325) (leaf 38521659407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 846815668756404478836625522758)) (leaf 434515632827)) (.fork (.fork (leaf 67626206978075) (leaf 69827109511223)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 460020114175) (leaf 22541666164743)) (leaf 469282267927)) (.fork (leaf 31339638497305) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 99517816152117)) (leaf 121509793849421)) (.fork (.fork (leaf 4587981) (leaf 841863304062557166928214392852)) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 577)) (leaf 53331750412365)) (.fork (leaf 55073325) (leaf 66527500509225))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 100615985504407)) (leaf 40134925950981)) (.fork (.fork (leaf 53330676293661) (leaf 1105924)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4227393) (leaf 136903762043093)) (leaf 1109271653573455062324326301760)) (.fork (leaf 53331750035473) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 109411541508227)) (leaf 1138976170883411369896697167948)) (.fork (leaf 53332689936415) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 4292987) (leaf 4260209)) (leaf 4407803)) (.fork (leaf 1059748007188411278803332268172) (leaf 124808731320451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 679)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 135805190037703) (leaf 66528037642313)) (leaf 54335955))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 69827243663455)) (leaf 454248047345)) (.fork (leaf 96214716899371) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 55974555)) (leaf 98416693764227)) (.fork (.fork (leaf 96214716899367) (leaf 47832447000599)) (leaf 4235779))) (.fork (.fork (.fork (leaf 4588009) (leaf 649)) (leaf 85218258313243)) (.fork (leaf 83022322917507) (leaf 4456911))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309261) (leaf 54712833)) (leaf 54494462076)) (.fork (.fork (leaf 47834058006599) (leaf 713101823203226734181224775704)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 470893077275) (leaf 92919001325703)) (leaf 861672762837928402911926845468)) (.fork (leaf 437334549187) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4358523)) (leaf 4407783)) (.fork (leaf 140204578660475) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 4374827) (leaf 117110136348821)) (leaf 46440415236)) (.fork (leaf 85214231748619) (leaf 4243755))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 1084492905179650891422031331382)) (leaf 68726792233005)) (.fork (.fork (leaf 4374801) (leaf 29139004465157)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 4506029) (leaf 87421577420827)) (leaf 1188499817268446144018875940960)) (.fork (leaf 4374813) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 51132727140421)) (leaf 70926620958785)) (.fork (leaf 1168683104938148213610415063128) (leaf 47245819920))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4522395)) (leaf 455590388467)) (.fork (leaf 140204713140347) (leaf 4538829))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 1025081454921766890906921844766)) (leaf 464718308107)) (.fork (.fork (leaf 4227437) (leaf 70926889590881)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 2163392811492445440261135065858036871672676356)) (leaf 841863303177095435342177665044)) (.fork (leaf 11545476112387) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 66526963769429)) (leaf 120407194820635)) (.fork (leaf 141304358969569) (leaf 478410187567))) (.fork (.fork (.fork (leaf 40132468775) (leaf 1208304440598833875863278780520)) (leaf 435857973953)) (.fork (leaf 437603017411) (leaf 4407687))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 85218258280459)) (leaf 4424161)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 4268551)) (leaf 56351433))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 4489645)) (leaf 121510330736837)) (.fork (leaf 58022805) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 140204578824415)) (leaf 4440531)) (.fork (.fork (leaf 100617059377319) (leaf 138003542139035)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 1124114240803434059977488121926)) (leaf 4424093)) (.fork (leaf 99517816021045) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 29139004497941)) (leaf 105015105904807)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 70927023824991)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 42334217674757)) (leaf 4456927)) (.fork (leaf 52212482138) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 26)) (leaf 4440573)) (.fork (leaf 1247920940039705221736103870584) (leaf 4227341))) (.fork (.fork (.fork (leaf 48453926946) (leaf 72018481422339)) (leaf 87421577486363)) (.fork (leaf 105015105871919) (leaf 4407707))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 66527500738633)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 99509896421429)) (leaf 53332555735073))) (.fork (.fork (.fork (leaf 54139323) (leaf 4374835)) (leaf 66527500640329)) (.fork (leaf 22541129293829) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4473305)) (leaf 105015105675311)) (.fork (leaf 40133852274697) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 34636696870927)) (leaf 4440493)) (.fork (leaf 58384761) (leaf 4473271))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 92919001391241)) (leaf 99509627953173)) (.fork (.fork (leaf 141304224751841) (leaf 127005338427527)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 4358521) (leaf 4424089)) (leaf 95111044505643)) (.fork (leaf 931005867408065628105368862776) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 911196409186092210183895384112)) (leaf 53332555767885)) (.fork (leaf 911196409186092210184164016208) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 53332287234073)) (leaf 55433817)) (.fork (leaf 100615985488007) (leaf 134702322327605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 1143923699357457876775989264462)) (leaf 4522421)) (.fork (.fork (leaf 31339772813353) (leaf 66524279119897)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4555263) (leaf 66524279136309)) (leaf 53330676293649)) (.fork (leaf 53823291506) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 441898509007)) (leaf 139103322218701)) (.fork (.fork (leaf 4522423) (leaf 4407779)) (leaf 43085619283))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 139104664461493)) (leaf 871577492225609516479488393296)) (.fork (leaf 4424129) (leaf 476665144109))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4555259)) (leaf 29140078370853)) (.fork (.fork (leaf 623) (leaf 51129505521691)) (leaf 68727732084845))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 67627817787491)) (leaf 52231030431771)) (.fork (leaf 123709622509721) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 85222151577731)) (leaf 35737953542169)) (.fork (leaf 50601672770) (leaf 56498907))) (.fork (.fork (.fork (leaf 4571561) (leaf 121510330736797)) (leaf 4301323)) (.fork (leaf 665) (leaf 226))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 53614971)) (leaf 5014110)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 125909316690019)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 4325753)) (leaf 4407799)) (.fork (leaf 4522431) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 1109252612881106658073752371264)) (leaf 87420906365063)) (.fork (leaf 464852542219) (leaf 4506023))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 46734412161093)) (leaf 53582199)) (.fork (leaf 4358501) (leaf 472235418401))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 1188499817268455151218130681952)) (leaf 4210987)) (.fork (.fork (leaf 106115691372719) (leaf 871577492225609516479219892256)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 55450203) (leaf 53331750395921)) (leaf 4571537)) (.fork (leaf 70927023611969) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 56154801)) (leaf 4260161)) (.fork (leaf 1208302022488926717672722595944) (leaf 135804653068439))) (.fork (.fork (.fork (leaf 57056031) (leaf 46173003905)) (leaf 122606218076311)) (.fork (leaf 80823433846787) (leaf 112706183602245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 131404458745903)) (leaf 86322065793051)) (.fork (.fork (leaf 136901614280873) (leaf 443777786579)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 443375084243)) (leaf 58384685)) (.fork (leaf 45636067449) (leaf 57730333745223)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 53331750363153)) (leaf 128104447402121)) (.fork (.fork (leaf 70927023349823) (leaf 53975463)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 435992208065) (leaf 58219437)) (leaf 599)) (.fork (leaf 136901614297269) (leaf 87421577519247))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 13745036271621)) (leaf 4407759)) (.fork (.fork (leaf 123709085573265) (leaf 137997098901595)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 72019286745091)) (leaf 70927023743073)) (.fork (leaf 137997098901619) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 990405230067978467210733617168)) (leaf 70926621139049)) (.fork (leaf 48051224604) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 4571523) (leaf 4358443)) (leaf 40133315338247)) (.fork (leaf 4506001) (leaf 51132995575837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4571565)) (leaf 139103053652125)) (.fork (.fork (leaf 22541129293831) (leaf 4440525)) (leaf 61027123585039))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 1138976170440675999679115264076)) (leaf 122608365592731)) (.fork (leaf 641) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 57809787)) (leaf 35736342749201)) (.fork (.fork (leaf 55528894341157) (leaf 140204577906811)) (leaf 4424141))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 861672762837914890463374573596)) (leaf 1143928535577245169356555534414)) (.fork (leaf 46734143692805) (leaf 4260121))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 135805324288227)) (leaf 57645927)) (.fork (.fork (leaf 53205321) (leaf 4260113)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 62126769446957)) (leaf 30238650343447)) (.fork (leaf 4538777) (leaf 1044890913106860332580175134758)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 139103322218709)) (leaf 4342049)) (.fork (leaf 1079557465668652625655670014100) (leaf 133))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 35736342732825)) (leaf 72018749874179)) (.fork (leaf 473846227747) (leaf 70926889607277))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4292961)) (leaf 72019286728707)) (.fork (.fork (leaf 53017886822) (leaf 135804250415303)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 121509793849485) (leaf 4522453)) (leaf 87421443301511)) (.fork (leaf 4489725) (leaf 926053502972490749277473914934)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 16084238292916330507)) (leaf 134705812644067)) (.fork (.fork (leaf 141304358985951) (leaf 56924943)) (leaf 4522493))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 4571575)) (leaf 70926889394241)) (.fork (leaf 4522457) (leaf 54319569))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 127008962797667)) (leaf 62129453998121)) (.fork (.fork (leaf 51407077454) (leaf 437468783299)) (leaf 4309291))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 767577834835439091427274276902)) (leaf 134705544077493)) (.fork (leaf 631) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 95110776004621)) (leaf 62129454227497)) (.fork (leaf 44) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 450892194535) (leaf 68727732084829)) (leaf 125909315919971)) (.fork (leaf 70926889525345) (leaf 54893079))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 43433863553039)) (leaf 35737416605737)) (.fork (.fork (leaf 56548065) (leaf 464584073995)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4211019)) (leaf 140200686117039)) (.fork (leaf 4432411) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4506059)) (leaf 123710025179351)) (.fork (leaf 575) (leaf 4276579))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 112706183602251)) (leaf 135805190037671)) (.fork (leaf 841863304062539150880236142612) (leaf 29140078338053))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 53332555735117)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 4210971) (leaf 1262776220732490710621275799678)) (leaf 8246941245443))) (.fork (.fork (.fork (leaf 4374829) (leaf 140200686117047)) (leaf 250)) (.fork (leaf 58399683) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 57072417)) (leaf 4292939)) (.fork (leaf 66526426865689) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 68726792429613)) (leaf 1178595087991454503742496538716)) (.fork (leaf 35737953558581) (leaf 123709890863261))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(incC true 22 44 7 (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 70926084087873)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 44535523156041) (leaf 58039191)) (leaf 4506089))) (.fork (.fork (.fork (leaf 601) (leaf 76424849481731)) (leaf 4358525)) (.fork (leaf 136905775308983) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 7147429601283)) (leaf 95111849811981)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 585)) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 4407727) (leaf 70927023808609)) (leaf 911196409186092209084383756336)) (.fork (leaf 4211023) (leaf 901291679798411096616602468428))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 56695539)) (leaf 4301323)) (.fork (.fork (leaf 130303739125805) (leaf 1158785629363652716749034913876)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 42817151055) (leaf 454113813233)) (leaf 653)) (.fork (leaf 1158785629363652716749034520660) (leaf 4276531)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 58384753)) (leaf 4555181)) (.fork (leaf 137997233119323) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 58384737)) (leaf 139104127393965)) (.fork (leaf 121506572230797) (leaf 1134023806189564056888371396682))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 945862961526514563876414799934)) (leaf 39033266823171)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 53332555702301)) (leaf 55827081))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 1267728283084220674327277469824)) (leaf 4342043)) (.fork (leaf 123709890896077) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 762606125262424593148619816980)) (leaf 57088803)) (.fork (.fork (leaf 57662313) (leaf 58384767)) (leaf 4440451))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 4563499)) (leaf 74225826193411)) (.fork (leaf 4424105) (leaf 55810695))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 4440541)) (leaf 569)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 931005867666333557036501762104)) (leaf 53002939))) (.fork (.fork (.fork (leaf 4260137) (leaf 4555241)) (leaf 55056939)) (.fork (leaf 1188499817268455153417153937504) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 130306960629963)) (leaf 106114751766673)) (.fork (leaf 53330676293663) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 49796268086) (leaf 1064700371882249584611597336622)) (leaf 4506085)) (.fork (leaf 52883652708) (leaf 452637237995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(monoC true 27 10 (by decide)),(endC h 62 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 54155709)) (leaf 24740152582149)) (.fork (.fork (leaf 42682916941) (leaf 643)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 55630449)) (leaf 436126442177)) (.fork (leaf 66527500738601) (leaf 4227421)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 95118293082253)) (leaf 40669405231)) (.fork (.fork (leaf 4473239) (leaf 55531042086981)) (leaf 55777923))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 827006209981051255601953849414)) (leaf 136901614280857)) (.fork (leaf 30238247673863) (leaf 125906229502117))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 72019286777859)) (leaf 53778831)) (.fork (.fork (leaf 42334217707533) (leaf 99517815234611)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 4424193) (leaf 130306155323469)) (leaf 4596271)) (.fork (leaf 4506031) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4588003)) (leaf 639)) (.fork (leaf 70926889607261) (leaf 4571545))) (.fork (.fork (.fork (leaf 122) (leaf 5021876)) (leaf 54680061)) (.fork (leaf 871577492225609516479488393248) (leaf 58384719))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 66524816023605)) (leaf 139100905971885)) (.fork (.fork (leaf 7194383321030331514884) (leaf 4374849)) (leaf 40134926016521))) (.fork (.fork (.fork (leaf 4538837) (leaf 4227369)) (leaf 62128917192777)) (.fork (leaf 29138736029701) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 47830836387863)) (leaf 69823350956063)) (.fork (leaf 4440475) (leaf 141303956185305))) (.fork (.fork (.fork (leaf 53926305) (leaf 64328745918563)) (leaf 31339772813337)) (.fork (leaf 4555201) (leaf 139104933028021))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 4522393)) (leaf 54876693)) (.fork (.fork (leaf 461496689413) (leaf 106115288703129)) (leaf 4456919))) (.fork (.fork (.fork (leaf 4588005) (leaf 4538831)) (leaf 4596271)) (.fork (leaf 140204578824383) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 70926621089889)) (leaf 46843117578)) (.fork (leaf 68727060930605) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4366867)) (leaf 4391281)) (.fork (leaf 106114751783085) (leaf 911196409186092210184164016176))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 26941189365801)) (leaf 4309265)) (.fork (.fork (leaf 44964896879) (leaf 53331750412305)) (leaf 4243739))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 140204444672215)) (leaf 4522491)) (.fork (leaf 1143928535577249675705230868558) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 127004935774343)) (leaf 98)) (.fork (.fork (leaf 4489679) (leaf 44535120011273)) (leaf 4342113))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 53332287348821)) (leaf 91819355463811)) (.fork (leaf 112711552868493) (leaf 1064700371882249584611865968686))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4407683)) (leaf 99517413531813)) (.fork (.fork (leaf 136905775554777) (leaf 58384705)) (leaf 4489627))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4358445)) (leaf 55958169)) (.fork (leaf 58384693) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4473337)) (leaf 136905775440087)) (.fork (leaf 990414902064898750246514917392) (leaf 4440517))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 1247920940039705221737177874552)) (leaf 67626341195803)) (.fork (leaf 4325725) (leaf 99513654517813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 4465183)) (leaf 35736342732817)) (.fork (.fork (leaf 123709622493337) (leaf 57629541)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 4227425) (leaf 97318390276241)) (leaf 4456879)) (.fork (leaf 122609976598687) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 861672761804897222335639683100)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 4555257)) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 99509359386645)) (leaf 140204444672231)) (.fork (leaf 935920755438411884356153589818) (leaf 54628696190))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4211039)) (leaf 4407731)) (.fork (.fork (leaf 4358513) (leaf 1188490447982663666200514658400)) (leaf 5021748))) (.fork (.fork (.fork (leaf 4563499) (leaf 16084304263614980227)) (leaf 42336097181701)) (.fork (leaf 105015642808479) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 52642485)) (leaf 4530727)) (.fork (leaf 139103322218653) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 4571585) (leaf 112707257475149)) (leaf 4309293)) (.fork (leaf 4424149) (leaf 50467438656))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 34638307647519)) (leaf 4424165)) (.fork (.fork (leaf 55614063) (leaf 119311441272983)) (leaf 4506063))) (.fork (.fork (.fork (leaf 4489629) (leaf 66528037642341)) (leaf 663578176264681548157429039108)) (.fork (leaf 4211071) (leaf 18143619719177)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 101717107974297)) (leaf 55253571)) (.fork (.fork (leaf 4391295) (leaf 4489665)) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 4456857) (leaf 85221748859011)) (leaf 44535120437257)) (.fork (leaf 4210975) (leaf 62127843418185))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4309289)) (leaf 4407703)) (.fork (.fork (leaf 4473317) (leaf 66528305913909)) (leaf 58384727))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 53221707)) (leaf 579)) (.fork (leaf 68727597867061) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 124807791796355)) (leaf 1005271996146377638875499642902)) (.fork (leaf 95115071037453) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4424185) (leaf 23641312026627)) (leaf 792339655980340863884071403552)) (.fork (leaf 48933703852101) (leaf 4211027))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [8] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 70925010329689)) (leaf 4424169)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 4309347)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 46574649350)) (leaf 445254361817)) (.fork (leaf 120406926319643) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 140203773255855)) (leaf 56171187)) (.fork (leaf 4530727) (leaf 4358465))) (.fork (.fork (.fork (leaf 43756789853) (leaf 56875785)) (leaf 1084509830362490931463398277174)) (.fork (leaf 95111849844781) (leaf 66528440148023))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 136904298930391)) (leaf 46732801122309)) (.fork (.fork (leaf 4473321) (leaf 85218258296859)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 4325757) (leaf 4260159)) (leaf 95115071070253)) (.fork (leaf 96218744217647) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4522495)) (leaf 45631544647683)) (.fork (leaf 35737416622125) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1010224360840251973481320742936)) (leaf 35736342700049)) (.fork (leaf 121509793341517) (leaf 432904823479))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 62129722662957)) (leaf 54532587)) (.fork (.fork (leaf 96210421899303) (leaf 4555261)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 52828443) (leaf 1257824460501553204927940493436)) (leaf 51944013910)) (.fork (leaf 4235779) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 70927023743041)) (leaf 70926889607285)) (.fork (.fork (leaf 58203051) (leaf 109410601984131)) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 15971647750865510403)) (leaf 96218475782191)) (.fork (leaf 583) (leaf 56335047))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 4211043)) (leaf 141304358985975)) (.fork (.fork (leaf 4292909) (leaf 135805726941411)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 866625127531766708720460546078)) (leaf 111610833232003)) (.fork (leaf 118208171548823) (leaf 51129237069837)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 841863304062557166928214507588)) (leaf 4587989)) (.fork (leaf 1049843277800734667185862017064) (leaf 53401953))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 4342101)) (leaf 463241732871)) (.fork (leaf 48934106505241) (leaf 59930430972003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 53689057392)) (leaf 66526426767385)) (.fork (.fork (leaf 130307497500845) (leaf 4465183)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 107212249784323)) (leaf 4473241)) (.fork (leaf 53332555767837) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 78624276406403)) (leaf 66526426865737)) (.fork (leaf 4473267) (leaf 56711925))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 4407755)) (leaf 4473301)) (.fork (leaf 130) (leaf 43354087511))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 53385567)) (leaf 4497955)) (.fork (.fork (leaf 62125695672361) (leaf 7129)) (leaf 4227441))) (.fork (.fork (.fork (leaf 58384681) (leaf 461630923525)) (leaf 4456953)) (.fork (leaf 62127843385361) (leaf 4440469)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 112705378295821)) (leaf 4456961)) (.fork (leaf 4571549) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 4506083) (leaf 62125695688749)) (leaf 24740957888517)) (.fork (leaf 455456154355) (leaf 69825498701903))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 62127843434569)) (leaf 615)) (.fork (.fork (leaf 53565813) (leaf 140202699514015)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 140202833862863)) (leaf 67627683438675)) (.fork (leaf 52232641437767) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 30239321546759)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 647) (leaf 4456849)) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 54352341) (leaf 40134926082057)) (leaf 671)) (.fork (leaf 4227429) (leaf 96218744414351))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 1158785629216065251710269030484)) (leaf 4506061)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 87421711769627)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 469148033815)) (leaf 4571547)) (.fork (leaf 76425118900227) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 134702859460661)) (leaf 140202833862815)) (.fork (leaf 99516339658901) (leaf 4227345))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4505991)) (leaf 141303956300009)) (.fork (leaf 35738356211759) (leaf 4243797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4374817)) (leaf 96217938911367)) (.fork (.fork (leaf 54663675) (leaf 54843921)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 141303956299993)) (leaf 58383297)) (.fork (leaf 4325697) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 881482221023039860632889884708)) (leaf 443509318355)) (.fork (leaf 99515801968661) (leaf 58384695))) (.fork (.fork (.fork (leaf 38790127635) (leaf 990414902064898750246649167888)) (leaf 1138976170883411369896696709196)) (.fork (leaf 55530505150469) (leaf 22541666230281))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 123709085573325)) (leaf 137997233119347)) (.fork (.fork (leaf 124802288099427) (leaf 657)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 1242968575382764907675556167798)) (leaf 452368769771)) (.fork (leaf 85214097530891) (leaf 130306960662733)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 35738356146207)) (leaf 4588001)) (.fork (leaf 56187573) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 69823216607263)) (leaf 57269049)) (.fork (leaf 51129237069845) (leaf 4538781))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(monoC true 12 3 (by decide))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2df414781a90dea318a653cc8915ee2bd45778ca715ea2bbc64b82c317aa2f64652864c994f28e45eb8bdd0586193438880d8994b31cc388826319472884650c5bd14a5327e62d88e714ca2be457b8073081224dc27d8a390fee0fd464ec9570849326e5418af515de116c319803f192132665648240992f32241c480d90f621c442de864d14a62f7c1318c72992b269431f82c698e727846398aad155e24dc27d8099094131ce62d88e7021e1fdc04c8937156613ea649cc8f1912324c2a88a210b7a227406c8c6914a6098c04c8c7309f62ba45ec82c298e71a842a88a210b7a036444e8c7299273224647889d0aa203645768af319230b0c5ea864c991f1a84644c21f191b21bc13189e1191632345578ab31911323664682e90ef621bc1aa8263147202645d584fa991b043c25088e718b62ab449b8ba5174e13ec51c866b06aa1dea645cab1156a32265328c5b126e321e3fb88e6990b2c7c5204c83861a0f8c2314c818a4a200263ec45b17c22f6c63e4c7f91e617fc4af880118e931f6541803f0c6631ee3268ae9058531e621284fa98ef062425586710a4a31d61f58c1d042531ce3268c6917be294c27d8263013131c6132807498df276c6354c6d8cce31ae3c8843c98d331a45748af105862f5c51c4c698c9a2f545ee82c315d628e2633c45516f21e9a632cb7b16fe318e22a8c3d0f4d31865058c5f93063176537837298b71b8c2ea4c598df615ca62bc37b0ae53156446857298a706b42b94c518c4215ca627c2930ae531363d085729897113c2b94c49809215ca623ca490ae531163608572988709342b94c418ae60b540ed4c3f8ae623440ed4c3d8ae60ed40ed4c3b8b96196261cc22f0cb130de3aa8658986b16cc3ee4c33842a1f72618c04f0fb930be52787dc985b1b243ee4c2b90c61f72614c5110fb9309e24987dc984b04043ee4c238e561f72610c7dd058a121a60fc7dd147a121a60ec7dd10a6121a60dc57303ee03e260cc573079203e260bc573003a03e260ac573151a03e2609c7dd0fca0eba608c7dd09220eba607c7dd01fe0eba606c7dd11ae0eba605c9f90cb130262758658980f249c32c4c058b8a1962601c7470cb130061fd865897ff018432c4bfd87ca19625fdc659008e0b4a5fcc6590a0a0b4a5fbc65904960b4a5fac6590ece0b4a5f9c65900fe0b4a5f8c52301f12fbe2fe80f897db1e0c07c4beb879603e25f4c02101f12f9e23980f897cb03e451888cc97c703e419b88cc97c303e427a88cc97bf03e449a88cc97bb03e42e688cc97b703e411888cc97b303e420188cc97af03e403688cc97ab03e452f88cc97a703e43f483ae97a303e424a83ae979f03e408183ae979b03e446e83ae97971c3c32c4bc9870e19625e3c89b0cb12f161d7854f01f12f0e1d781b901f12f061d7899701f12efe1d7863101f12ef647283ae9777161c1d74bb9803e0eba5dbca8f075d2ed639083ae97670e541d74bb1915e0eba5d7c3af125e00025d6c3af045200025d5c3af07fa00025d4c3af00ce00025d3c3af0dae00025d2c3af06be00025d1c4d103b52e8609e81da973f24540ed4b9d8b62076a5cdc3e903b52e6652681da972f1b140ed4b95810e076a5c9c9d303b52e4632e81da971f0b6c0ed4b8d8fc6076a5c5c48f03b52e260ed8aa30ae52e1e0ed87310ae52e161d381da9707076c4e285729703076c165857296ff076c23f857296fb076c521857296f7076c1a1857296f3076c42c857296ef076c438848696eb076c28f848696e7076c0c3848696e3076c4ae848696df10d41694b6d81560b4a5b5c9f305a52da633f82d296cf0bec1694b65901e0b4a5b1c9bb090d2d86325848696bf0b042434b5d8f9e121a5adc4870ba61f725acc239090d2d5e243827f0fb92d560ed815911992d4e0ed892911992d460ed85c711992d3e0ed822511992d3654082d2969706341694b4992c60b4a5a3c60505a52d1613782d2968710cc1694b4193de0b4a59fc67905a52cf617b82d29677201c1694b3985a6020c32c4b3785a6274432c4b358cb60b4a599c2d305ae1962598c2d309161962597c2d301f61962596c2d311a61962595c2d30aee1962594c2d303c21962593c2d3076e1962592c2d300121962591c2d315421962590c2d30ada196258fc2d301e6196258ec45d05a52c6e2ae88cc963307144664b17935a233258ac2b911992c4e23888cc962303a44664b0f8d5a2332586c74f11992c2e1ff88cc961301a44664b0794ba2332582c6d911992c0e1b088cc960323343c480f895ff233405480f895fb23344f880f895f719f44664af9919a203407c4af7919a048c07c4af5919a165407c4af3919a0f5407c4af1919a00bc07c4aef919a29dc07c4aed919a0dfc07c4aeb919a224407c4ae9919a151407c4ae7919a13dc0004ae5919a05840004ae3919a17440004ae185a60d4432c4adf82fe0b4a56ec94d05a52b6e2f782d295b3096c1694ad78ee60b4a56ac41b05a52b4e000808f11992b4600089d711992b3e000866311992b3600082e111992b2e2158000959302840004ac793d20002562c67300012b0e012800095831bdc0004abf86ea000255ec88b00012aee000890b075d2ae600085ab075d2ade000885b075d2ad60008943075d2ace00085e3075d2ac60008413075d2abe000807d075d2ab600089cd075d) (ReplayFast.packedGroup 6 0x31841554e3d8c1a051425b8e3b8e0a1eaa71cc45b07120c14713ce270c2938de38284051c6b183425b4cab995622e40264e3387c6317c0644e319a7a0b3a717c55b0db538b65258d310d8538ae3e988549c5328842a884bf12f2389e03b88d902d21fac2b5847a9c4b11ec0b480769c470f440c54e21987e1154641c91918ba320c2e04de79bce0a125e9cbd3182630640f14e1f823226da70ec9c11c371e4c07885db14d1386640085609c2f055448c4e158c9a383446c4e138ca2384651f823f0dd211046474e0f94ca24da706cd95097e1e4c53485db01e227040828771042e16d42f684970fd60e942b587d308f621540b4840f00ee067c30a8a03060a00fc388845b144205442de8c6912ae31e451c8a5304c6377416e4e0b91fa2252704cb690b71381e2ad81dc9c0b09f4701c8d903d61fac4624df99bf22ab449b84a1192612fc3c98a690bb603c44e0810511b138065c384149bff23b459582ec9bfb346c60f839d0e4a0ccc51788470b5a343c5df8bc317f9325e6448c970e2228e45ee864c9bf715c45da82ce9bf3316c473810f192612fc3c98a690bb603c44e0810511b137de6d48a389beb28842a884bf1be71e4c46c8a69020a176c4e080f09b8f35bc6058a9f078628bc15b85ad001a371a6f8caaf155a236408289c101e2176c5348793097e324c65884a10bea24dc6f7c66b1bdb2e9427d4deb8b7a1ec41614de9850a379e53485db01e227046f2c10511b136d66da8aa89bc70eec0b389389917350c4644c79956e31e46454de199fe0bac405840a98d30e2436783f50b7a28843d8871118d1373e6b78c031b9d377e30d88c89bbb2ea45d68c729bb72f241a08dd71b8226fa6eccbc90682375c6e082c69baf2f2461d849d068221026eac3a91551374e6018bc9182230344df8dc1124537464138a229b9f066c45e4dcd83f623c4517875d0a69372e3968dc987a2110a6e3c8bd0a822ff26e2c5b918d5370e4d583ba9b83288c4138a9e9b7f156c2be4dbd987608826ddc7f118d536e641382109b6f1d7449c8a2f135623c41dd81fb1a4e19226dac3a9002936ce1e184e7001936c655483a9152d32765d78bad14722adc5788c8b09f632742128c6912ae1c446d686ce9b5f294c51c4ca395d22bac3268a390e22328a6d6ca210b7936ae6448551097e07326d4ca5304c5323e0e689030376323a6d3cc1f184236961f5821312be04626d1c455063a31746d0c30d07c5367e6cb87a69903307c6108c809b3b0a3c18683e308c6170448c4d9b8992187422a4d99842e033c44a88fd0f1e298451985610bfe32a4255839908ea101430684b70e0a1eac0a282dc9b2f29bc37a4c5d98ba06a262fcc5f0179365644e8c8e991303646444c8d924232326c9c6e312e931ae1408c6a9b2302d44fe4d8f8d120c0a6c6c8150971362e2cf82069b130f7401c4d8794fe1c2a6c2c3851131360e2a581b69b0326543174d7f853e1eba6bec45901a935ee50d869c9af30c8c41c4d7789b6052a6bac3f100ad35ce1a988689ae314640c04d6f92a217c26b6c25d0ee935ae20f80929ad3042c4704d678b0607d26b2ca8b0e39358e1c788a89ac3155c0df4d5f934a18fa6aec2b30f89356e23580e29ab3154c6374d57837a31ba6aac99d18dd354e31b8c6e9aa30aa46374d4f8f7631ba6a6c6e30ed5352e637843b0cb1352663780b10cb1302e6058c6e9a8f166c6374d45840631ba6a1c3d918dd350601a8c6e9a7f29ec6374d3d8e0e31ba69dc38318dd34e644b8c6e9a6f15246374d35836a31ba699c2e318dd34c663787ed18d934be637810718d934b663788df18d934ae637858118d934a663781f318d9349e63783c518d93496637801718d9348e6378a8918d93486637871918d9347e637838d18d9347663788a518d9346e637879b0cb1346663784470cb1345e371808c9a2b27546374d138cbe31ba688c2df18dd343e37184f1075d343639f8c6c9a170fe46364d0980ba31b2683ca5718d934163688c6c9a070d5c6364d0198da00ec1694b4d969a31b267fcc6d0e1a0b4a67eca1d18d933ee34f8c6c99f30c946364cf7907631b267ac4dd18d933ce0a68c6c99e324746364cef8b7631b2676c21d18d933ae1f98c6c99d331bc38f8c6c99cf31bc1c88c6c99cb22ac6364ce398da15646374ce198da07046374cdf98da269c6374cdd98da19046374cdb98da1f1c6374cd998de11b46364cd798da03946374cd598da28b46374cd398da296c6374cd198da0a8c1694ccf98da1ecc1694b1d963a31b2666cc6d057e31ba665c47718d933260768c6c998f28d46364cc58d6231b2661c33b18d933064268c6c997f31bc636868908da156418187b70dd932f641882dc9977105422a4cb998de21b41ec88c30d0632de00a8cb5875214ba630cc6118ba29bc02285a9061a0c7414781a90dea3192638c80b18da2d345a48c70993b0e245d78bad1752325c3d88a390b7a2adc64586cf193a13ea658cc8f1912154444e8a2101b216f45298c689967246435785611952308460f85c108c632cc62e8a6f18c2308414781a9194a1bd41a68c6508ea0c741cc85a909560aac0aa8cb099670c3402283e305560c740aa8b5719030fac6408212996314941094ca991e630846544caf853e1ebc6078c1311f132b61348212995723cc654c95f0425329662e8a6f1702)) (q (ReplayFast.packedGroup 6 0x1ad2766cecd1d96085c2f68e3902a231a44ab8c79147238a41d08cf3163a33fc6fc8c730ee2098c79480530b6a294c35a869b05ba16f479b85471842166405786dd067226dc65687430f7a20bc0ff8b6700ea13f450687691e5e13ec1968a6518e638e40a88f290d6a316c47384250fee088c49b4f4191b2085c2f687eb0ad611ec0b480770c2a31041828f4117fe38a41d08c031752299416e85b50ee237c419686b49e8337e46538771069a014c2da869b05ba151c2cc80af0dba0ce46d389b69e7f219421c4f3d9096298279dc78f11f93ce658e824098cb317c34883e318ca0c7279bc4a3084e3242719ce3306393cd66a48d1117961fcc0fd4e0b819e1e3c7054f33994e2364182861500ee05a423d856b0fd617b40a282dc9e331abc202860d096e1c143d58c4115720b740a281cd0bda37e43b885b5019e225447e878f14c228cc1a68ca71e322362798cb7d1702318a77fcd691dfd3cbe5668ad116693cb65bd831d16f21e9c6cb828f061a0f8c3de882e9e572bb45798c91025a1e4c53485db01e2270408288d89e53016428d818318f20fd451c4f278bfe12ac1cc80eb0466066417f80330c56246c41887ab05ba1c1465484b70ac2183435784049e4b36644a58df903993c8e08784a111ce24dc5568c5a9e432d5c72fce5f1e3f320c6cf4e679cce3a4a78ec781080d3c6e2da82589e331fac78bc3051e2b15ac712ce250c2939ae22a87a7111239aa648c38914421ec43888c909cfb15446ca8c8919213b5e76b8e7d19513c4e5b383d302293c465ef868d087e1ad40c18c729e1f302c6b788bc9b4330446068c3b0cd22102652cb83194a368418e4f0d842e17b2785cba91bf20732650cc0b1ade26e2651cbe517c62f845ed838918d2328c4ab82c318f21ec46508a389e1301e466d888098cf310461f8c5d851e31746cb8c669c3b041470e4f079c262362782ce230e593c0e27383c29e0336d44644eff90da322a77ec4811a52271a77dcd6910da3bd277bcd6f19fe3bda77ccc99145208ea77bc8e919ea175a77acd1911923bce6da8c949de3359456383189ddf35f46098c0d1c5a299c6f4cde904213bb64a587e69dd70a3c3484ee9981619240b188bc9dcf084c74888009dcb352c24e8c3b121d3b8e1998a9d18453b860cf8a029dbf35bc60588bc9c6f0ea44634cbd869a390c119819905fe00cc315891b197a1eac6598e36990730f422a8c8306393b762038edb8f020cfa76cc3d106b13b5e640831c9d6730040cd8eb29dab12fc6ca864c9c2f2d5c70b4e9d9ade302c294849d1d393b4e6028bdd17be066c759839d152e0ccc23788471552343c30d8c8a9cab24642e08e5508c539a65bd8e689c9311ec72483a09da30f440694e55988239545bc8b7b0f4e0c746cb8e2187c60a3c1864e559caa388273bc8f30f0a246418e8e770e853b3e6858aa4995b32b40fe4ec78a7e3b1a765cba5175a3b2a766cba7175e3b2e7458df89d9313242248ec78c3a22246334da7923230840fe871508c617046d34ec59aea08b26d3cda7063a2a141098a271d871d0c1344ec18982094a75fc78f02493af610b894b04b237e42da8ba905b93aee63f85609d730c3c0058b849d6f23cc2b04dbb8b7236ea75acd6f11793ace6058d6f11793ac674984630b822462757cd7d076531961478c5d1b2e3192756cb571c2e0e6435784750ac20d3472a8c7e9d5735f45524e7591e639d43c24ea996b22e1435985dd03c93a9e2ad81e69d4b14543f34ea39952158271ece3d05b93a866c687989d3f183440882529ca3394448c4e9d8a6a378c3244e9b91b21fac2b54e998192115462e86909d2f37243514e9589921e9c44484489d2714fc147830d07c60c7273fc4ab1cfe17fa73cce5f0bfe12ac1cc86af08ea15841a688f31cf21e1263bc4e517f6054a738cd7d1ce1384e2bf8e129c23074c7084e419c82008a630cc610c71323e1428c8e9c2f385c63b4e439c860af271fce3f0ce13a4670b85249d1f0c7441783e30f79318e29f8c629b4f2d5c6d34c819c2e2d5c6404e8d944e2a1418e4e29842e17b424b83a50fa6215420785371bce38a418287710b7a16d416e8ddd1b523272745c2dd1d1316d43b84e87875216ba742c87b1d07139c0014e819b0e1c245cc82049cff0c7448c8e7d87c6394273dc401022939e661f8455063a246430e8743099239de5428a269c7b101471e4e758e8624626cecca91b3a0c72739c531102139c65b88b75000939be0b383b097a735ec5e94de79bce323a736c49b0c22086a72acb7f187e310422a87a71caa2462734c84b136e2d5c63a8b7f1cd21584519834d187e310422a87a7123222243a18e6b8f3a289c48488a298eb07f43c28269023231d2734ce6709921c542318b5718fe170448c4e678a7e112430e888918c939962648c63889218744448c629cc70adc3494e619aea1d4a72fcd9d063939763de882e9cb704544174e59860a1c42710ce210639395e29884b69bd3209c3ae4df5991e37d46468de90fa139566cb85c10c3a118c26487149ca71d0c3c24e5188c617026f2cde51381393e6a5890e9bd3322c6f483a0991734646454e4d87a20be2725c30502d201dc30a4e4982d201dc4bc4c6d9ad631b2723cd7f026d31be5198a6098db10843bb8c6d02ba31ba722cd7f0419390e5498e4185e238fe0c48e179c2e) (q (ReplayFast.packedGroup 6 0x13246108c1f195a1d0c4a28a2f0f2a0f9c351839d17aa37741318baf175a2de45bf8455063a236430e83e30fd614fc23187bd0ad6272c46585c1105e11ec0b481cd00ee38e470686150c9a0c143328c9d14a6138476086190b3a00dc06187d11cea16440bc4ec18426257c08c83eb16ca3b046088c0d0b72248c6358d791cf61fc2792c7a71b2e222430e873708aa2dec680831d07c6118c3de85c1105e2d9c7008d0907d604644af82129b5f14fc6cb88cb0f4e2dfc18e83e30f7a36ba65dcc13181a05e468a8d530a113b066088c0f17f23c3c02d877f0b7231ac3f88b410802200c25681150d1e3b02766cd911e161dc4029869b17b632c41a6891918ba0c3476b8561146629842a3859904f602bc36e8339136e369c2648c21195a1d0c62185e506660f9c3518c11181a3b346c88f0b0ee2014c34d85470b3202bc36e8bdb19620d3419c891918ba0c3476b88b9009a15845198a610f1e23f444a80cf04f626dc6d384c90892310c2f2833307ce16346098c0d190a1e9c6cb88890c3a1cdc22a8d0116de3c9465d4ecd8b7231dc6358bcb1af21fc41108b3918fe1e9c5bc8b7f08aa0c7430e83e30a7e1ef44658daf905e39ee5a08e7a98ff11246098c0d1b2e222430e873708aa34047008f2599d2342c0bc8d150a11321610b85ed1b4e132448c8c21195a1d0c6a48bd515fa37741318baf175a2de45bf8455063a236430e83e30fd614fc3de856b139620bc23d861902d2073403b8e391c1a18540a8864d060a3ca43328c9d1be2167401b8a530d6a030c2708bc703f634443e84df18ff225f401b4de79e161dc4029869b0a8e166405786dd17b632c41a68339123231741868ed7117201342b08a3314c21e3c47e8895019e085c2f6827b136e369c2648c430bca0ccc1f3858d1a922f5457e8ddd182630345d78bad0d4e21cc276845502f218747168d150a7e365c6c089cb0f4e23640e68e391c1a05443268f290cca29f43fc81fb178e1ad2658cbd516fa1154785877100a61a6c2a38599015e1b745c088d90f4e32c46cb89b70c3a13246d34cb197b62f645eb884b067229841a6878f15ea073447e864d112a033c7064ca99822303c631cd770b4539d66be8c13181a057c6a9885e9b332f1c5ed8d191abe3a4c2268a7111861cb454f8333145e17942d68bfd188e310a749cd691a323bd44648f010e6a26142568a2f0fe216b46358bfd12b616e270bc8190c363c0273fce171cfd3c066b48d191abe3c044614f338cc20e9272fcb8317022df472f4f199ad6254a644cc8905853b9e60f8c211dce0faa63dcd6504f1365667f8129167a08f26facba905ba16d43b88d65039a38a46fa8955074136ae0e68be117b612fc6d58d9518f53b6e59e8cff111e10043fd823d1db610a2708c1051c2139de57e822a9cfb34045c386ff1a0632ea64dc78d1a4e27da798cb670dfe245c2c54c758f2629a42ed80f1138204142f6894b0fd61f9c2b58cf31c913ac65aa8b4f16d2159c2904e6994a617d275ecbff1806236475e80cf112a23f43c78a61109626dc7348eb11e4e07340be8661074a1f4c42a840f033e280c63a8aef15ea2bdc57c8f31193639f42648151097e369c73b82dd0ac21abc78c8405193e183425b87050f56051479985ed174a2e9c3f584fb147215ac335847b02d201dc30a8979060a0e8464885bd14a617d419686b498eb3af4067889511fa1e3c5308e6918ea07345c48eb11d2623646008bff180631041a68a331b3215842f68e751cee1fac3de84c90ad620bc631847b02d201dc6548a65196207fc3f3894b1bce37c41d0832d0d6932c675e80cf112a23f43c78a611cd22e247588c7518820d3451985611d2639d43de882f1cee132463188d91b3217b43f5856b08f605a403b8ca914ca073430a8305192e2ffc6018cb11d7a033c44a88fd0f1e29847348c7517123ac4620834d1d2628cc2b08e750f7a20bc73b84c918c623646cc85ed0fd615ac23d816900ee32a45328c03039a300464287e7129637c419686b499630e844bc84bf19621a9435a4c859d7a033c44a88fd0f1e29847348e9317123ac4620834d1466158473a87bd105e31d426981cd1b3217b446c87eb0ad611ec0b480770c2a0c1473b84c918c632a45328c971a1234045b28cd116b6300459b8cf3190932a60e68615060a325c6cc85ed1c72054463489571a1234045b28a330ac232a46688b5b18022ffc59b8f231e4a324c3f384bf03fe25e41d08cf309a6321463f8ab500e631e263fccf317fe2cdc63f8c9900e610246c94c85957a2b0445f839f0e4e2a641878a0d089611f427e824f190931fe6008b37127605ac2808f41061e2834225847d0ed22144642cb35190a04e411e4e69970639a263acebd019e225447e878f14c231047588c75069a28cc63f8560992f2abc55b8abb15da2bcc5328c9118e6325c2de826317ae36ba64bcaed15e6325c1614def941a1da459a4cb1992632c479185f51bdd3d0649d8501061e112c1398851047a01d45888b0515f538262ee850098eb3af4067889511fa1e3c530884b136e246418e8f3109922a14513874318e932163f88c8518d6382459a4ebd91b2085c2f687eb0ad611ec0b480770c2a07341828e1318022ffc6018b3718822e2475e8e291e821f9c1d084c91cce3cc4631834d12323b345d48a6505ba16d43b88df1065a) (ReplayFast.packedGroup 6 0x324e0e68ba7192537e60e68ba71bf1316e78582dc9ccf1c5473384c89d13377416e4abb95763a2462d4abb975a0b726d4c1cd174a324e79184bf1925316e0e68ba51bf1321e6438c5a9d5b2dec5c18eac9e573ca479585bc9e533ca46d48abb155e3212794cab71d8e28e2642ca6518e53b1e7638c8501f2259c1d74c85990a233444980f8990b00044c783ae9d8f3b1c64280010c4e0eba642c8cd070203e2763c0f903260eba658cd8f059931e66ee8263175e2eb43678a5312ae31e451c4c5d923231741868ed70ac23c2c3b880530d36151c2cc80af0dba37741318bdb188617941998cb1069a0ce44db8da709921a445198a610f1e09ec47e8895019e085c2f68ec7190a3ca446c87eb0ad611ec0b480770c2a07341828c9d14a638e427082170bda23643f5856b08f605a403b8615039a0c145ea8bad175e38343268c971cfa25e41d6839d1a9237c46008d9115e236bc69e8d3f07421f444928a29047537c646c8e7d1ade0e746a48df11a821b4c6d78961039537c61ce82170bda1fac2b5847b02d201dc4bc879314d2176c07888c51be224646108cad0e8610dc1f383ab019238c42c68afd1e6938c63e88e31182630346f38d0705e614e437680c716e63a3a6f3c179021a38b468a85091b0233a43d285389c630e8468c8c051ab638c46108c1f1b1227d2794cc851e161dc4029869b0a8e166405786dd17b632c41a68339136e369c2648ec70e6e0eb44658a47123231741868ed70ac228cc530878f11fa22540678217129617b4092827b0d22308465687431886179419983e70d4616344b68bd517523c8c6498ddd04c62ebc5d687e719fe3ca4785821712961f9c6d384c91232308465687431b2e187422a8b7b063a0f8c3de8cff1826303441781ff16ce2d246f38c7f172631ac2348179197638b40648d8119ee285429c4c6b905e304460685b918ee31ac6bc887f0fe2396c3a882529e531e9c5bf831d11b20f8c3f587bd0ad611ec0b481cd00ee12fc71c8e0d0c2a054432683051e5212ec64e8a5309c23854785894b0fce223c4174e159c2a339c63a8cf519ee1f440648d11066220bc3418b4910da102c25186b49c2b12ec67f8afd0eb623a479a87d09cfb2ea47918c93097e0732792cd0705e614e275acd8913e937c66a48ce71be21b4c0648cfb19e20e840f58c0504fa3ad26f8cce71ade35246d789610395379e6c1810d1c02342c0bc4c859e161dc4029869b0a8e166405786dd17b632c41a68339136e369c2648ec70e6e291c48c8c5d061a3b5c2b08a3314c21e3c47e8895019e085c4a588b9184232b43a18bd5175e2eb40268c851b06379c6f88bdb12323c2c3b880530d36151c2cc80af0dba32c41a68339136e369c2648c5d061a3b5c2b08a3314c21e3c47e8895019e085c76385ed1bba2ebc5d68f251e52054471c81cc9e4b35245ed8c430bca0ccc1ce891918423c2c3b880530d36151c2cc80af0dba32c41a68339136e32b43a18da709923174348830d1dae15845198a610f1e23f444a80cf117201347928c851bce2f545d78bad13961cdc73e84550c3a365c3d381cd1c2a360c06782170bda37741318baf15e228e452986651c723b3427087f91b4a302435a4ecd9b060f6c4b480369be31f9c67f8df11e16085c4a587e7123230846568743175e2eb45bf831d11b20f8c3de882f16920734706864d097637826f8c7a71b2e187422a8b7b063a23641f187bd105e2d9c5a481cd1c02383466d864d05d601d2763cec7089139f66b78d831a922de45bd87a7063a365c1f1861d0f7a20bc5b38e7d019235046d78961039537161758b47081623fc58d87f11be237126d2c6651b4a36bc69f8d410fa2032408880a507b536963328f0b019e085c4a587e705d60f6c4b480369b5f35bc3244de798ba0c346f34c859e161dc4029869b0a8e166405786dd17b632c41a68339123231741868ed7117201344db8da7099230846568743190a379e6f38b7f0a863a3a6f3c7a71b2e187422a8b7b07a63a3a642cf0b0ee2014c34d85470b3202bc36e8bdb19620d3419c891918ba0c3476b88b9009a15845198a610f1e23f444a80cf04f626dc6d384c9184232b43a18c430bca0ccc1f386a30b1a30446068c851e161dc4029869b0a8e166405786dd17b632c41a68339123231741868ed7117201342b08a3314c209ec4db8da70d2213242248c21183e32b43a18c430bca0ccc1f386a3182230346f385b918ee31ac5e58d790fe2088459c8daf0c3a11545bc8b7b108a3cb43d3831d19762d0444483e30192232c2318f310b823692642cc7f0f4e2de464284550b7231dc30e8c6b179635e43f88221167236ba63fcd9718fe187422a8b7b16ce3a3a792cf0b0ee2014c34d85470b3202bc36e8bdb19620d3419c891918ba0c3476b88b9009a15845198a6104f626dc6d384c9184232b43a18c430bca0ccc0ad83e70d4630446068d9112563c946c18de70b7231dc6358bcb1af21fc41108b391976211422a8daf0c393c966c88f0b0ee2014c34d85470b3202bc36e8bdb19620d3419c891918ba0c344db8da7099211246108c1f195a1d0c7928ecd17d22fac5ed8c430bca0ccc0ad8d910e9224ac6a08f0b0ee2014c34d85470b3202bc36e8cb1069a0ce448c8c5d061a3b5c45c804d0ac228cc530878f11fa225406782170bda049413d89b71b4e)))) (q (q (ReplayFast.packedGroup 6 0x1af281dc4e708bd40e61d483c1184534ce1d480911a6540de1d480e71a1d40d61d48276a0670ea4456503187521f82817c3a9053540b6077817316692bee077887915f539de07783351ced40ae0778a3aa05303bc35c502781de20fa812c0ef04692e164fd88d51709408e4fd8947166938064fd850b1c0140864fd8266a03f27ec0b6501d93f61ada80dc57b10462ff27b5c57b0e823daa5f3c57b0abe2f9a80cc57b0386343a80bc57b132540561e880291db1404e1e885e5188540461e884d50281403e1e883591ed540361e887cd17cd402e1e887f5157140261e8853ca00f0f444d7500587a21c02801c3d109f140061e884569cc71a5418b8e629fff1a544278b589d1f1a541cb8e8e9ffb1a541398afa9ff71a540214ff98d2a219a7fbc69507153fd634a89329fe71a543eb4ce58bd2006c6724ff18bd2181c57d4fef8bd209447004fed8bd224c473b4feb8bd21f7a7f4c7d105420ca27f3c7d108b613827f2c7d114423232734ca390d6a0fd40c14ded94721ad47348dec9fc7209c4a28c429fc3209c0098c229fbf209c4ec8d329fbb209c2d68bfc9fb7209c15d8be69fb3209c3558d0e9faf209c4354fd5904e12327e9c8270d8d3f4614b8e629f9f2aac7314fcd90c238027e5c1771c013f2639b8e009f8f03f45c24fc583ca2e127e1c57917093f0623c8b589f7f0d1c6724fbd849e2cd27ddc50316693ee64a08e8e9f6f212473b4fb58b9239da7d9c5e11ced3ec60c88afa9f5f14ac57d4fad89623b627d5c8f71db13ea60b88c429f4f0d246214fa58a0e310a7d1c0cb02813e8646d8c229f3f10746994f9d921a2ff27cdc05f1ed53e660e48be69f2f191c5f34f95936a2f9a7c9c09715713e463228d0e9f1f07f44db4f8d912a033a7c5c45b02a1323e5348c8e9f0f146c7c34f8992ae3e1e2128c869d3b361c74e4dc79802371a6edcd5f1bb537666af8dd89df335a477c4eef9b0e3bba6e9cd5f1ba53c966c78f249d9f361c5334d7d9afa3b3a6bfcd7f10493e166be80049f07361c1b54f819aee0c1a7bfcd7709813df66bb881c9ef7360415a4f799abe15a27bbcd5f137d3dd66af864e9ee7357c4614f7195c2145a7b7cd8905f93db66b581489ed72bfc43a4f699afe00aa7b3cd6b0b6d3d966c785389ec735f42844f619a9207ea7afcd8f0fb13d766be885e9eb735f40ba4f599afa0d2a7abcd870dcd3d566c3887c9ea7359421c4f519aca02b27a7cd870a693d366c38a669e9735fc08f4f499aca1a0a55ccab9093d3d1e6c78a6a9e8b35ac12f4f439b1e1952797cd8f01e93cde6c086429d97361c53e4e7b9aca0c62760cd8704092fae6c3859c97d3361c1ed4da59afa077a766cd8f06d931d66bb84609c2b36444954e5b9b221d2265dcd870e1131ae6c3803697272d6c45f4c7f9abe25c2747caff1161398e5c4882a98cb35dc4cd4c5f9aee0a9a6cbcd770f71367668d808a9e23357c0e84ed9971229ca725ccff1c953ace57f85131a7e10fc0cd8eb310ea3b641ce4daf981636ba6cacd6f1b2932866048ca09cef2d3473b4f399ad23ce2774cd6f1dd1322e6b48c8a98e335bc6384e2d9afa38b277ecd8f1df931a66b28c9a9a2f2f3468b4e019a023802784cd8f1e1138e66be88cf19c615d26e7cc0b1b9d3bfe6038efe990334fc7594e799d5a39e2763cec70811329e6be8b4f16a60e8c66585749b4f302c69f8dae9dcf3b9c6d38561194e094a78bcd771432252410586349df32c7467c8ef89daf357c6088c0d0d1a376a773c8cb1abe30446068ee71dae3c5c5b487970b162cdc6404f17839a232c78b80cf042e17b471c815111b21fac2b5847b02d201dc30a830518d23c42640c68d1bb53c5e5f08cb3080a183444a88111e2e3b5c7738c3d190236746cb87a71abe30446068b690f2e162c1768b3700d6094c5008dda9e2f0d0478b4ed7987a32046ce8d970f4e246476b8c5f1b2218940648d4f1dc938a60bc896f11f93b9e09f8ee69b4f1d445a0881f11962f846108c1f16d2129c08a8213027e36441f58ee70ac2369c067889511fa1e3c530884b146626dc1a681191cbe257a6d3cc1f027e0fac50a8453103e1f6c6af8be1039a30446068da7069a38a45a88b5507421ee46038d5d1bb5369e64b8919067226dc6d3811912be17042318c650192353c772cb87182230346eb8ee51cc6117a78bcd5f18761a346e94ca798b62f8465984050c1a07345d4812510221e3c44a8a61019e28cc10b88d9069a17b43f58f17194d3c5627386169e23357c61d83411e22374a725cd6f00ea0a0c2eb4ca39b8231da73acd131ce9324663c85bd19220c140e64c7d9ad620d2744cd6b09b1387670e877111b2085c2da85ed1d1231f43f5826302a215ac651847b1c9607326efcd191ad209846ef4c7d91b231f43f58f151035379e54b8f3587521eb2718c8ff167a3bda656c7f318ed383613682f518b93c8e28788fd0eae1e3a707cd0f07a2211a559cd77025d37b633582e9094237b45598aaf1c1d37b66f68f229dc31f4c42a840f1dc1319e0cc8e7f8466390e72180eb073239fc1868c67095638342ff4e139c2623626f8c39908e9387646c8e1d1b55325e36e8cbd815e3c1e2cc8c5b8a8e1a6c62d84191e0d3c9e0be8c9d993a3c9c72f8cbc9c1b397c1a64c9d9caa3c9a62dc0530ee20fbc62d4df99bf21dc42da8baf05b9) (q (ReplayFast.packedGroup 6 0x3a1463d5127a0ca449a8b7d16f191545ce7468e5297d312645f451718cca2fa28b7d00b075545b66d68de51c36418a8b5cdbb219a027c6f751699796430a8b3d0651bd545965b48fbaa2c741746f5515ba0ca456a8b0cbff22bf35146fd515d9daa418c5748c88a2b732348a88fe4a2b3300c6a28ddea2af3e2c541905d15d2417a8aacab1156a454e5329070a2a32ba472c4c979e7a325c79d914f9f1a38728a6c917217d452e5238b6f0d4e14747e48cdb2119452631e8e00a28f343485f5145a02a10347aa514381723dda8a0c3d31f913b2629f8ec8a27f2d5c89ed0591c3d44ee7489056a273379470d51379f1a448289aca470a7e40ac6cd8eeb005a340c7e65133802a32d43969001226334445ea912f98f643ec88e512d80b636ea877d0ef17063a32895d06515ea2bbc89351299ab202242c28f5aa24f3f946468bd51cb144965aa8b4f16d21482891caf51daa2bbc5ea90631911448610b8e8b0bda447e71390f4a23b34447a4511b9cba3884887d10f1b4544665778c8922122bd482e8deb18f238ec72c85ed1c4d445e8848af520ba3f947f38e5918f2441e7128e3b220d44565e68bcf18f5444e5c08b7d22233bac74c910f987a367a886c4b5101638cc72e4bab9d4a3a6c7128af515de36b4879d0f31cb137b66f68bab0d6a1b3c0c14bab974e2eac639510ba0ba3232884cf331dc1441e2f68e9aa20b41747f35103897a144c7b98cb718f544066888c071796322c77d87350bf2430a87fcd3d20ed43f65ea905d1fce344463d8f4921f7285c85550f99a7a2ffc146827d21ef41dc6d88f0ea1eb2bd45778c90a1e741945ea8deaa1e32be457b8ec71b2708ec6c950ef97022df429f8e64a1db43b457b8af515de419472c8bdf17ba2f546428deb1bed43b657b8aef1b5a3224875cbd917ae37dc64250e997921bac64a50e7980a30247248da9192639a46424dcd95fa35246e64f8780e613ec49b8a390d6a0a8441e87391f0d37166b78d871b8936de6b78c0b1b6d364e53280731b2532e66038d6519713bd66038d691de93b4e6b48d3d1da53e2603984fb126e28e41fa8f88a1cb01cc27d89370d6a01647c34f3f9aca34e479f4efb980e350c77d50e399fe35bc1ef85d6972733443c0800f1725438658f87810ca629027b8cacd0f0201547b850df99a2177454c8b92a1bb334c2ee874b0da9393e5c38167141e393a86dccd301de24b436a50d9963e03bc0ea8a40a1af33444fd83bd1725435658f89fb13862902869c57b1342037a7b0cafd0af60bbc7b050d187a2119c06f50cf99a61a5403186d4a19b2c7c34a847d1481432e66885e90e4e2e4a864cb1f0bd21f5452050c7970e209c2668e4ea18b209c3e080dea1872bf441388f11ec1430666881e9172542fe66881d9172542f658f82c9148142ee56686cd1ee142e65c383131c9d42de5c380bf1c9d42d65c386931c9d42ce57e87ff1ec142c657e81171ec142be57e84a91ec1326e6b287790a26326a792ccfd1e493ac63cb8add1d6142b65e78d63064142ae5e78d63028542a65e78d630d31429e6c6828aa14b36340d250a39ae6303c0d950a1981e35cc4c64c99963a35a464c4de1969235bc6f0509f9b0a305c06b4e6196aa3982762cb551d8942765b98d8d0e25426e5a78d83114d42665a78d830aa9425e5a78d83134542566c28b51129d424e6b680b6a123360c60a85f2a11f33fc6b7875aa11b33fc6b78074a11733fc6b7840aa11333fc6b7823ca10f33fc6b785d6a10b36344bf5083979e358c26b50819ace1d8a83fcd6f1816159283ecd6f181626e283dcd6d046d41e66b78c0b039541de68c8d69119141d668c8d69139137ee6b48d191bf541ce6b48d19059d2b9e6b48d190ae135d66088d7518361f2a6bdcd7b15ce2912838c07309f624dc3678f889a2f3334413876f1a2d35366b88c0d1a99321e532893713c2321a837cb3904ea1e2a6cecb5b09ce17ac6ce506d96b60ea412b8d9ca0d72d6c413876d1b3941a65ad84171b39419e5ad817b1b393c9e46c81eb1e4e19843974e1191b238440f54f3391b23c9c7994e2b874238ac2078536991f0e8464780f10bb539660e68e590c993b5676a81cc9dc33b840e65065839a0c141c45063839a12fc2a8506185861f4431984e0991b0b0c3e887b11919417e161863302a13886710831c9c7f0fac0268801117137c61f5834d1c7e37c2709c3eb009a38fc3914e199c320faa70fce1f07d532f61a6850f197a28cc0374e41869a013472084749cff0d342558df098df31bc1a64c97992e0ce41a64e7382f2094c73f8e7298b705e41298c5b12de0492783cf0704f605e272bc1791cfe395a633cc670d0a094a75fc2531d7e316a78dc2dd0fce3c6c7094e3b85ba38ec0a2505d807e1932775ceeb0191390e72185cf0a1d416e3ab850e9d872464761821298c324644178c610b81394e7298918a0b3257c1094e919d22084a82bc04d09561c8a64ec04d11e622e2752cc9d1d492d663c08a3716b12cd63c085e7166941563c08428a0a71e0442b50518bba1acc5ac504f8bba0912826c5dd05313b660b3811d1db1310e0b3885d18852ff60b384cb17f9412e0b386a8a093059c553504782ce25aa611c4e703de308a822c4e7026a2ff255cc4e713be2ae2687c4e70f92343a821c4e70c15410627388b2a07f139c1ad503d89ce) (ReplayFast.packedGroup 6 0x291c9048e21168e422c5d18d9f1906452c6dd81af1e263182935ccf71c9642346cf802d190547b69248a831f1647b47f4526995e22bcc923526797c249966378e9b24c73cec2f68f8d042d49866c185851f66332478351e99f163a6c8f4522d948e2d1c56b922d2119497e6c185851f663324714525d8d4637247be525b9ba21d72786d13f241247cc79d8f0ca4b3223c0ff920ea4af2ff43da52559822303463b5253923e3172928cc11181a31da927d183211949365798af1175e2ea4111832d1f1147ce72f8e5518dd3ee65a38fb923e5492e82e8af115e6491a924cf331dc1491e2e186a50475473e42191cea48b2b3c5d78ba915e208647c452438a860f4c47d9110a1571d4408a4f4b9e9642aa920d1c72372399c8778e511d363a8c2f682171f1a3cec6378c3f18823b2291dcf8d1e7636041f38e4d195e48ea8f1cad715da2bac5d78ba918fe1a948f1523f967a48f6094908aa4770de482d52398c7a48ca91bc469246b342c7e4523399822b7c7d9523196de3f22917c925145208ea916ccd91f6548ae8468b431d363922914cc41187e489e710921fa43e368a88fcc79244636b2912d22517c2447c637522598f236b474d8e25244739645749166a4433a64775921f96f2367a90eca8320c23f9c90dcae920b93be659d8ef8a4332d142c5521795be28ac7d9521581c23ecc5998fc8a4272cf447f908aa423164c1be920f9b3e366a906c80b1bc22c6c6354ef79e1631e487a906519223f9c4f68c9d227631bc79d8f8d042e3bdc776520b993a39447338a47238e308460f8b491c9642340ff8f211d2238fa77bce511cce291c67a8c6f1e763e3410b85ed0e2a360473e8e1b182630342178805079e474c65e8e2d027641246308b491dee392c84682091b2207fc70191111a760c2c6a98cb0a413308460f91d6a40f05bc70491fb10a242326e2c751094d481635285c31f1140965798ad9168e33fc8128af315e22b645a38cff162e2c6410c908b0476059419f901d199e433459a86872409409663f86df0eb2298c812901d016642346e28cd713ce45aa902c9e718d547fe5a38e2523fa1d9463f8ac523fd480e74d85ed042e3e3479d8c6f24032d445a78c6aa3ff38948ff8bdb1f1a3cec63786a5193d47fe10b85ed1d3547f68e391b921de47aa78ed1c723723a345a38afd19222bc45798fb911fe47ec845833f1e3a473456a85c3047547ee29f859306fa39928fccaf315e239447338765168e2ebc5d48c7f04321a947c451f79ca2388473388cb148e397c5a38c791b5a36ec7dc8e591c4a3a6c2f682171f1a3cec63791ef211604a40d78d9f19063c4c6304fb9948e1d945a38baf17522bc457991cd11fe051c56a908b1f1220dc5638fb8a3eb431c2b78f2ea3e747bc75189cb148e36ec6108c1f211612ec58d8c6b0d4e3c847488e18a3df3a8c6108c1f23dd47c68f58a47167a2f6c6108c1f11fe3a6c84585ed042e3e3479d8c6f1d4644ec8f7c59306fa3c847488e18a3db2f54718905d1e663b828f5cbdb1cce394474d8ea31c1717b46378e0b042d44268e391b918f22bd48848bab222e43bc82e87651f16477c5a391e515aa1d1464f51e598fe210c5628c9ea3cf479c8f28e9b1f1647a67129064a3cf2f5463c8dad1cb23a6c71251e5968e471c8dc8c791d3638948328fe719ea47943b286df0eb2399c80e8e4b211a3ae40ff8e5ca3cb2bcc5788baf175247446dd8ad918fe210c8f1cac51f1147865798af1175e2ea435285c31f11477e5d78ddd175243967348ab1156a2adc87251db9e1617b48ed8eeca3bb419474d8e24a3b72bf463c8baf1bba394474d8e671c4a1d94523906519223e2c7f38af11c6239a46dd8b4715b23bdc58b8c7ea3b32d5c7488e3ea3af2d5c8eace911c3144ee610913a9e1b3e347868e9aa3a732cc2028f0b1e0e38a489bd13718dd47465798af1175e2ea48e68ad5239f1d147c451cd967e051c63f513fa38e308460f913ea397180c62e4c9da38e308482c8c9ca3932d14229858aa38f3c2c79e8c971e7644da8e2cc13181a355c7b151c3975e2ea473d8cc302ae3e22868ccd321a147068618a9f1ee546fe68c8d49179221b486190af22022a7c822879f1ee546f677891bb81ba08ea8dccf8f18423b0a8dbc8cb1f1a3a7c09f81cf1bfe42fc0358d091e4146d61468ae69b3b30e40448d9ca3673c9c71290ec9e97304c6078f4aa3632f7c5ee8fd8a35f307470c51ada2122a0c57b8af515de43ac82e8bdf17ba2f5464290611bed46ae7568c830bfd46a672f85fea34f2d145a4918d1c91469653280731d8e40628d1c6a70b263f228d0ce511876368a8cfc68d1ee54676299907ea3372f645eb8d0ea1d73f9c8758c8ca33326045735197983a3a428cac6ff18c1464e5778af51cb232228c8cce71a7e34e48c68f27167a463e1ef9088a31b3a9474d518b989a31547c14c5998b231447c1518997c2404a8c3ccd307520abc06f4c93987e3e526d4ce7d1b52324c7ec5185a0c63b547f28bd513c632228c1c88f03fe3c7a8c0c26112aa3f9c6f6517f9a221fcc5e58c7b196a42c28bece59191136d664a8db520e545ee8318ed517aa3222852ca13214945e636581a712aa350c5ff917506ce45e28b6cabb1d163cac8b691551bf237dc3528c84a2f3322c68f83ab22ef3b4463e517597fe186c6a1895520ee))) (q (ReplayFast.packedGroup 6 0x4afc969918ca5973a8c728913b22fe4b2c73388cb1842307c9618c6116d23a745b48bcb24123a8c7288e551966101474d85ed042e3e349678bd51cce291c710924915063e2c7f4905d1a22430c8578f610e4a40ec26792d11d46394473388cb1e6630446068da717f230144208e2b1af24722968d18d169249ac846908b1c66336c25d8e751b3e4b447144e9da3be2d2c0d1858b1d2204fc70c524ba2ce37ac82f906123be492c6c88c6116d22d2c0d192d8a4973a8c9048e511c4231845b48b4b0346492c9048ea31e663a6c2f6821718c2068c7288d5b1c4249246108c1f10fe0cac934863b20ba38ac6a18bff25aa460c8c68c81001a2a5c7538e83208632d427f90731d6a0cc46348bef1ead492e9258e9d066238cc96e92d89d3b2d2c9048ea31e663944710863b1c56350c5ff92d9230646346408e9d073a3a9c96d9188a497492492552fb9b764bec97892f525c23a8c74d85ed042e1fcc5e58dbb1f1a39447338a47182230348f6918d257e300463092e9054a4baa97ac2ad23bd4bc69248a8325c23fa48ef8bd518f23f9c8f0905ca5f7417c8ef92fb18c24b7c978918ca5f74924541905f18f237ac97d8ea318c23a8c9048e9b0bda085c6dd8e5525de2cfc7289249182230341b791e120ba4bc48c68d3f180236bc006839d1d4e40ec27f8c77093a368c8098b6709be4b6497a8f54a5f70ab483052dfa5be388297cc49d1f4d4bde7518e55175e2eb47538be7033641f297ac6ff25e70cc471952f186de2cfc7518e511cce291c3b292091c42460c96c908b1666262463f52ef967e3e347518e55196610147288e671196308460f8d7910fe3a7c3a892e525db3a4470c52eba5ce32b2974cea71ec2349c6d752e796823a8c7288e671196395465984051842307c6bc887f1d3e1d449728e911c314b965b2813f094d4b8e6008daea5c33a8c90487f3179636ec7288c11181a344485790b318c240ec6e18b41195a08846bc8b3917f230ec6d192d903fe36446d3918ca5bf10c4294921ea4e349245ea91df1f1649c482e52a796924a9a96ec6250dfe3c7a96dc4ff09be3d5296ccea31ca2399c4658c21183e162c96bc13f23a94b565b48ea31ca2399c72a8cb3080a308460f91b723a94b4e5a4926aa5a3320c2348fc8a59f399c6c182e7021a368c7148b6f24694b2e5ea8ea3241244ec8bf8e511e6638849248a8318f2364496192cb18c2460c8c68bcb0fe64b347f48fe723c24172965cd911d4648247288e2124922a0c8ef8fe918c2460c965918ca59b344486187251b4e301431d8e2aa59734fc5ea8d111e6630046d38a97205e32d49628d5b22394b2626991d4a58f40ec85752c59a7e49248ef8f8b20ba2bcc5788a83175e2ea46ad8c7b21f643e4715846509d23e1a961cbd518f236b48328e591f1647848ef52c1a0fa0b9c2998c5ca57f10c42948c5ca577389463c91672576389463c8dad22ce2f5472c90651f16394473388cb1cfa3f9c6888bcb0fe6430c39a8c611696068c5b4858b1ab649346c48e491a862ffc839517f9c4a31e46d6916717aa39645798af120ca3e2c8ef91cf1c4a41947c5917f23bd496e92d8f4ea57b34f46d752bb9c4a31e46d68bd51cb22bc48328f8b15e6473a95cd0f921f545fe63c8e2522ce41947f38d111b5a2f5472c8f8b1cfa2ea46ad924d1c922f2c3f98bff1a8642c48bf902f196a375488e8c8b051a43ea95bce9b0bda085c7c68f3b18de30fc620920ea56b35e43758ecb0fde3a7a959ce9b0bda085c7c68f3b18de30fc620929ea56303845b38fc8a55f35e463b52ad9016446c630913ea55732749058c60a553150c1e98f1ea54f33d4927514f9d7e3a7c8a752a595de484674d85ed042e3e3479d8c6f187e4842951d1a31e3d4a8631e8c82a53b4a7c30c929ca53f150c1e9920ea53b3b2c65d86650d4e483a94dcaf315e248ba94ccaf315e2055c06e823aa237471c8dc837d1016164c88d52119882484294bd22924c94a565798af102ae037411d5137a0ca3f9a75fc6af080a3c2c75f8e9f226d49ce3968a9f1b9237447bf8841116e4a3e61d8c5ca52731e48328fe719ea324487a9293251e42348478ecb165612ec58a81270d0e204c75c904d0d4e49cc700529382ca40743438ecb197619943538eb8a5233be4715528f98f241946488fe7163633d48474dcb9b963dfa946cb3d19ea4232945c2e50ea23b2c78985431e3d49b67658cbb0cca49b2944d18318c14a1e6638fb2a50b49ec8ef8e2524d2324274bcf811d2e31da941d26923bd4a0666487c31f6549e65ed92789dbb2d445a78ec0a48b471c8dc8e8d15b2324492291fb204a473476e9212a48b2bcc5a38cff15b21d944e58c7f239a2c6492290251d82333c1be859313ce3f1c86c8fbaa4ff31e487a916717b631ba912cf0b18f23a947768bab042e3e3479d8c6f17b6489293ed1f324c63a6a93dd24915063e2c82f906517b62f54712905d24f32bd49325277a0fe36c48da5275851a3c9a6f3cde71ecd49ce6718e7aa4e32bcc578924915062ebc5d4815701ba3e1a937cc3b1b45474663c9065192247447f351cf975e2ea48e751f1a31a389291fc0e11456320c6dd923f1b3d452e89d91ef1d46394473389cb2412388472f924919763b2c8a591df1f16419482e8e2523e219946dd926d9b3e1a9c641514ba3de3a8c7288e671196) (q (ReplayFast.packedGroup 6 0x394473387651caa32cc2028c0f18223034832911f1f16477c9848ad70176497c74f8be798ee053c309925ca63b4c8c7518c6122fe44ec72a8cb3080a48247288e211cce31e46088c0d25024c749508f6d18124bf47198d410e9a0cc46d78e29001a3e3481d82171bae17b46d18e9b24724c967129136a5fb48247518e511c424b7497e5323a2fe2bf489d8ea31caa4c8c5e48341264a44ec991834117923a8c630917f15fa39447338a472412388472a8baf18422eb460f8be722764c8c1a08ea318c245fc57e92091ca238847338f0b18f24c5c7c682170bda3a6c7129065223e4a847768c091dae368c5bc92391b3e3f9c26f930a97cf496c601849d260e368c5bc8d9f25fe447c7ca8f9917ce38947819043209213fc8c68c951eaa4b4c882886d18a638cc7b78efca64b36ec98b8f8d042e17b474d8e25223e300c34692ff1dae3ddc7818fa4a5ff300c34684df1eee3d546df84fea5432b7c5a08a47230642348458cd902523ecc9508d9ea6473a8c630917f1ca2399c3b293231d4631848bf8afd2276394473387651caa32cc20292091c423c2c97f932525fe3a8c630917f15fa2ba489d8e55196610149048e511c42399c924931b24b6360c92f8585093a2ccc56b8e291b46477c5bc8d0b1f16367c7e4906520ba137c8c18e251eaa4c448c653259f1a085c2f691e91d36477c9848e2515ae35e405d911f24b6360c2c2849d1f66368c6718cc916ce3f2462d9183029e3bb49888f54a64736ec98b93219f1a085c2f691e9263f477c5a581a323c54c5e7518e511cce45fc9408adf15fa44ec72a8cb3080a2ebc6098bad181a4c5c92f8e2912b638b4267813b1b722f9c3ae8f5709be310c961cd571c9d4c4698884fea4b73044606925b18ed4c6e7518c61168244ec72a8cb3080a394473388cb1842307c6bc887f1d3e1d449728e911c314bfe7518c61168245fc89d8e55196610147288e6711961d946108c1f25fe47a42f682171f1a4c5c6bc887f1d3e1d4497291d4a63b3a8c7288e6722fe4a043b28e551966101498e8d8122fe2bb4575913b1d46394473382490eca48249248a83175e2ea43a682271c664c6c7f48cc119fa3bc415692c2a63b38a47c682170bda47a498dd1df05124c2298ccaed15d631e47c58fe7239e477a935cb3d24d54c2e9858da6a62f3944733928115be395465984051826303492f903d1c514c5617a826d243d4c4e9798fe6a3db320c84581291b3d42066ab90b69edb36048bf8aed15d644ec7518e55196610147288e67049248247858c79231a3bb4712821720ca3e34714874d044e38cc7f38cfd198246f281ecf4f1bd337a471652f5a5ea133c27f8f5d1eaa355c26f8fa6a5eb36fc6ad8f74a623300497b52ffa3be068c98452c381ba3e1a940cadf25014c268ef8b3f261f478c8ef517fa27648247518e5118f245fc987917f22764c248bf913b1d4639447338a47241238849618e0d257e38cc63092d3231a4afc7858ea3241239447108e67148e38347198c6125a63bb410b8f8d0fe60d045ea8e551966101463c8dad1822303471290651cb2300c97f82a51bae31746d1931125a238a411392991fcd4c467518e55196610147288e672412320c62792d11dde38a2961d17f178e2f5489d8ea31caa32cc2028e511cce48246108c11181a2ea49618e9b0bda085c7c68c6106821fcc98892f5231a30246db92e91f060a9400384b31bae210462e8da317ee31648c58c5320fa00343928a971e0640f481f90c3205e3cd464a8d271a62347c68a8d11215a38a47b68e6d25a21e1c71991ed21014c4689d87f306822da475192091d3617b410b8f8d178e395465984051ca238847338c11181a37347a78d311a2a17647728e292076368c4208d0b08d22fe47e492cb23064632984cc03178e30446068341195a0a946df8d5b19294c3e8b38e25261e4b7c8c68bc906824c24630530f86822f247518c6118f2459c7128e55175e2eb46088c0d18064c248c692f7054a375c7d3853320fa00343928f031fb61a347bb530d9b223a8c7288e67148e48247108b3d24d6422c719812905ea367a985cde31ea94c2663c91671c4a3a8c7288e67148e48247998e2124922a0c8c192a7169242348308ce719d633cc7938e2b10da4c161468ef4a60f4c1c346819b260a3dda983cea31caa2ebc5d68f951f323c0c6e18f77095a41f2982cdb320f94c0e3f98cad26034ba415252ff978e36fc6ad8c94a5fb2da47518e511cce232c6108c1f16823a4470c89171a0a42fc2c587fb116a10047e48f20a3db120c7a152f596d23a8c72892091c42460c5a492f18f2e4b6296dc91723a94b466838b6908d24b3e37f8fc8a20b3a8c7288e67148e4824710924918f24a9c93891049d3b26f46be52c3a2fe31e4712906525863f9c5ea8dad2532396277ccea31ca2399c0b78c21183e4b2477c52c39d4631845b48bc72276394473388cb241239f46088c0d1a220d043f98dcd21863d841988a9f0e4a0a947198dd71082368c5fc86ff1a0632546d38fc910da07e472491a7018e162a938d1832425461e8c38d32a59736dc7a7524b9a2a04346e652fb905a47528bfd13b1d4639449049249150645fc97d92491506492c96582ad24e14b2e82f82ad23bd492e751913b22fe49245418c79249644ec8bf8ea31ca2399c52392091c424b2c7068e3318c2) (ReplayFast.packedGroup 6 0x32ec6c1822116724b62654d33b1c65497657e8c03267e45fc7518e55196610149048e512626463410b8e251f1a324492e933d0cea38ca92ecb411d4648248bf8e511c424aa473388cb139639546598405181e30446068cbb1d964a2c6c18d851d3e1bac05c925d18ed4cf67c68bc71b023db42c88e28a3a33a8c6308b41241245fc7288e212552399c4658c21183e474499e932f1d46318499f8ea518024bdc0d08e550bda085c7c6920922fe394471092a91cce272c5d78bad1a8236bc3928fdb19523e9c99b8d4f1876360485b8d831975474699d8e3299532d047288e6711963954659840519063c4c6c587511d3e287c3098ca8a66f001c7518e511cce232c9048e211caa367c7d384011a9e37fc6c48f2ea67f2d048bf8ea31ca2399c46592091c424bf409481af1b3e3c4c641533d9d4631845a0920922fe394471092a91cce232c6108c1f267a39b47518c61179647dc9998c01168248248bf8e511c424aa46c38e671196272c6088c0d1a8236bc0068725152e3a9c81d8cb5206638dc99f8d4115fa3a8c7288e670eca360499a8f8d042e17b474d8e2520ca3e2c8ef933723a14cfe65d8ecb1b06361411090c3167230ec6988d151a2204542c58c5d1b1636242998fad1e5e241c7bd533d9c664cee7488e1916ca245c2c55339996a447299bcd111ab63d2299acbcb1b023db48bf8ea31caa32cc20285911c514cce57e918d1c4a41946488f8b23c2477a98dcc7913da164498d8fe69e3f29d44c58f1e95c321147145313a4123a8c2f68e9b1c4a41948bf8e511cce291c7108e7d1c363c2c63c8eed26562cf48f792fd251a4c4c1ef8ce719b233cc8b3911f1c0639247f3923f0d1a0a344368fb315c23c02998d31b1fd14cbe7518e511cce1d9463c91e91d364c247129166a65b3a0465d8d9f14ea320a8fbcbd522fe361c7518e511cce291c9048e55249247bc909914b20ba3e2c8fb91dea6572bf48bf8ea31ca2399c5238f0b0bda3bb474d91ef24264ca67128c90a64f355c6d08669262340ec85a4f6f9a9e431a927d00f0739314e8bf92091d4639447108e6724be320c6cf898b17aa272c72a8cb3080a492463c8e8118d6029447a8665192241747128fe71d3634446d385ed0e4a085c6dc8f8d254e38a298dce751c514c2e6c184ed21863454714531d854a34547b04f6d9a2a277498e8f6ca3db393c859531d9ec2133a953d17f1d46394473389cb241238846098c0d1cea38cc92f8c831b46367c6ab8f5d1b021114740508192fa477a989d17f1d4639447338a47167a47bc84653219d46394473388cb241238846108c1f0c324aa45a08b69022a162c2008e911b3e38646418b5f0d4e3f22882cdc321654bbe2118c5ca62f0b9476052fda2fe3a8c7288e67148e47bc845530da0ba3e2a92fc6a716de29d492f4f6d9826303468a8d531eb94c8e8bf8ea31ca2399c3b290651f16477c6488ad912fa47328bfcea31ca2399c5238765241238846088c0d227645fc57e932325be31847b692091d46394489d932325be36448bf8afd1cce39546088c0d261a4634712911f25fa4c5c5e483410d1a300c6e98ddb1eee2ce46d1872d153e404c6e882f518ee38cc6c1925ea62f4bf49048ea31ca244ec99192df1e164c3477682171f1a45fc75291e9231a389463091df25de4c5a7b6cdbb262a38cc9699307231a3a946d18e2523d2447c98f868d1806376a98ad3151c41497e6818fc8a5fb48247518e5122764c8c96f8f0b261a3bb410b8f8d18c245fc72a8cb3080a399c6098c0d15be4a0497e925f1eda38a47198e2d05ea09b4621813aa64745fc57e913b1d46395465984051ca2399c9048c7918c24c8c8828dbb25024c849898ea31ca2399c904874d1c664c1c6d18d571dc94c4e7148f8d042e17b474d8e2520ca447c6018ed71b4648e49839312a64344146dd8ea318c245fc7288e670eca4c847518e511cce45fc8828dbb25022b7c9918c6115fa44ec5238e55196610149048e2124be38a43a68e3325a63db460092f7260e368c61d9080a60f2da431e92cf9a064b3a882d3231d4631848bf8afd227639447338a47241238847858c79220a2f241a08c03260e4a9c882917f15fa44ec1a08bc918064c1c7518c61168239447338a472412388498e8e25231a460c98591eca63b44148bf8afd22760d0498e8bc918064c1c7518c6116824c8c5768aeb1caa32cc2028e511cce482463c8c11181a419488f868d1dae374c7bb8da316722a7c9858dd11eda31dc68582b124be3f2456d86ff047638cc19881571fcd4a9e7c682170bda3bb474d92a725a63894719906506623f9a882cea318c245fc7288e670eca441498e8ea318c22d048bf913b1ca2399c52392091e66388498d93171c4a314c5ff8c011c564634679924e98a73a8c89d917f18c24c7498d93171c4a2bf47288e67148e48247108c11181a314c7519209227645fc630931d26364c5c7128b4126462bf45768aeb1caa32cc2028e511cce49245418c11181a2d9c985918d25ee0a9463b8d830b0a497c7148ad715b6342c8ef823b1f921bfc719833102ae3fa2629cda3093a30ec63b82a50f6a4bdc727918d1a9e4b4c71951059f1a085c2f691e923be0dbc984530b9d4631845b3932322fe44ec7288e67148e395465984052412388496991831c6642343a68cdb1c520ac47e4531795fa))))) (q (q (q (ReplayFast.packedGroup 6 0x4c8c6dd8ca9264636ec8fb9332a64745fc75193230c323182991d3231c4a3a8c8c692fd18c1452e25d8d9ea6472bf499d8d9122fe3a8c7288e67119648246108c1f20ca4c8c7c591df12fa452c10b8f8d18c22da458c8b4b1c664b6c2c5533ba2fe4cec6dd8445267636ec8bf8ea31ca2399c4e58e55196610149048e21182230349518bc9266a314c6048fb91c66497c78f8c831b46367c61d93411c4a3a6c97b85ed054a085c7c68675265a4ad46c18840a68348247518e511c42399c8bf933b1b763ee4719925f1906367c6d18f1f2546314c6049335179231e48329167223e28ac9198fe71b4e00343928f031b721a349a086eb1eed3ee69518c5318124cd45e48ea31caa2ebc5d68d411b5e00343928f031fb61a346ad8f7298a74cec6dd917f1d46394473389cb148e48247108c531c66497c78f8c831b3e3ee4712918d19ee423c33a8ba31d953ee675192091ca2314c71993351f71314e99a933b1b7645fc7518e55196610149048e511c42399c7858c7918c24aa497e8eed231a085c7128f8d20ca459c90b8a2b250248cc6718e291fce4ac46a98e751b4604ec61d86691c9d4cd699d92a3179236ec8bf8ea31ca2399c4e58e55196610149048e211822303457e934718124cd47128e9b0bda085c7c68c612552314c751920922fe39447108c6125524cd47128e9b0bda085c7c6933b25464d1c6048bc91b76399c4e58e55196610146a08daf0e4a4c2c99e8cba98a738cc92f867518a6320c6d18d831b3e30ec97492b5054a210299ad2a326764d1c6048bd5179236ec8bf8ea31ca2399c4e58e55196610149048e2118f236b46088c0d20ca396499a933b1b7645fc7518e511cce272c9048e211e3e19d493653359c6635046d7800d0e4a3c0c81d8c6125522da49368d811eda4cc47bb80b9266a360c353926ea66b4aa44e58c6b0cca0b946cf8c5b266a320a937d26f10814cd66859140a6632f246dd85f9218634444f68fe6a68f3a8c7288e67148e482471093471c664cc4712918d25a63182998cea31ca24824733917f1b764d1c7198e211e3e2f544e58c791b5a396433a926ca68f36ec75193471c4a463497e8c60a68f2f546dd917f1d46394473389cb1caa32cc20292091c4231e46d68f0b1cb2318495492fd24da3bb499e8216a6930a3477d52a3a67636ec8bf8ea31ca2399c4e587651caa32cc20292091c42318497e92a326924d2c7128e9b18024bdc2f682171f1a4d1c7518e511cce1d9499d8dbb18c24a8c9a58e251d3617b410b8f8d25fa4d2460092f7099e45fc72a8cb3080a49245418d411b5e0034741933116d23a8c904917f1ca238849548e6711963ccc6108c1f1696162c6ad8d8920e63a4471584d31c314cc68ef905f14564a049199330a68f38cc92f86751b464cb461d8d8309da4d1a9a5cc7920ca459c7c5931ea6933a8c7288e670eca31e4752918d23d2389498f9166a5474cec6dd8ea318c22da4904917f1ca238849548e671196308460f8afd25464d24951933b17963a8c904917f1ca2388463092a91b76399c4e58e55196610146a0934b1c4a3a6c60085ed1b5e085c3928f8d26164cd465d534b97aa31e46d690651cb23e2c8f091dea69338cc7488e19122e34148a6858b0ffa2cdc62952a397aa4cec6dd8ea318c24bf4904917f1ca238849548e67139631e46d6914b231a085c7128f8d1cb22c6493686751c654bf65b48ea3241245fc7288e212552399c4658a4716924bf4846811519b62e849514b1997962f54751920922fe394471092a91b76399c4e587651caa32cc2028c791b5a419472c8f8b24da477c6c08ad916963db463f8e29163213b46355347a16e355c71453419b7645fc7518e55196610147288e67242e4d0466693458cd247129a0c9cb14564a0463587ef18b54c6e82f91de9f733a8c72892091cce45fc99d8dbb1396388463c9167145619d4996514b97aa45fc6c38ea31ca2399c63c8dad1e1617b47768e9b229638948328e591f163ee48ef53379eda38a2993cbc918063a8c72a8c0f182202e46e98f7718761cb46df8fa7247f37248e8c8b71efd4cee99d917f1d4614ec63051efa2fe3a8c7288e67148e48247108f0b18f217b47768e9b23de38948e8923f22cd47467518e511cce3c2c63c85ed1dda3a6c8f48e2523be48b48b34ca998c21bbc8ef8f8b20ca4174712927123194cee8bf8ea31ca2399c46592091c42308460f8c6125522d0499d8ca923a2300c99392f71d4631845a0920922fe394471092a91cce272c6a093371b0232ec6c1934319062d9c96c533796823a8c9048e511c424aa499b8c8316ce4b6299dd33b1c654d0e5a08ea31ca2399c46592091c4239546cf8fa70802353c08a8b39216d4c9e65491d118063a8c630933f241245fc7288e21255231e4989918d042e38947c69167264e4d0c71290651f1a2d0475192091ca238849548e551966101496c859126362ce45b38e291d0e368c6a99340a68719d47195327979245fc7518e511cce272c72a8cb3080a48247108cbb065e03847148c831b46367c61d92b5264d4d0633490b899533a8c6308b41241245fc7288e212552399c4658c21183e32a47368ea318c2474492e8bc718062d04904917f1ca238849548e67139630446068d411b5e0034753903b26822d0475192091ca238849548d81266e320c5b392d8a683) (q (ReplayFast.packedGroup 6 0x2bcc909920d21b2027c7dd52458c32202c5b4917f15fa49ec5ea91c7237231e46d68ad9162e43bc8f58e251cb2491478e9024962f2d2467f8765148e232c63f908d211604545678cd719d62c5c5d086231f76424c8648976a4bb45fc9928c78a65714fc5a4908d1c9607fc7325325993a482c93e8cf526494d1e5238b49238e46e47468bd522fe492463c932f1c4a49e482e8fe719ea423472581ff256e1214758815721e148ee4de8e38a65f2d245ea8c791b5a419472c8fe71df233d48468e4b03fe0484888525386821fcc5e58c11181a430c857875d20763e0c6eb9252a4df440410b85ed26470a347014bf99a222f2c6088c0d0fe60d0486190af153e40ec4208bf91ab6325280dc1ff111e3ae2884d17f15fa49ec8ef8bd517b6489435784051c6a442287ecd5b0fe62f2c8bf8afd24f63ccc9248c791752359468890c30f52065c39a91e10c7632447158d4317fe322c14690fca4e7471c6108c1f04863afc3a892e5227949fe6018b4917aa2bf48bf8c791b5a39f470d927f1cb23cec93c88ff24263e3484381ff0242223c10b8ce719d633cc88885ed1c063924198828d10da44748ffce85191542ae8e391b92156397277bd2791cb14a4e712929318f241947f38afd17b645fc77b811b13ba474a8f3d17f15fa49ec91291df12fa2b648bf8afd24f6479c8ff90f4a3cf45fc5ed8c6f1e763e3410b85ed23ce3a6c71251e797aa31e46d692691cb144268848c6f24c6479a958cc791b5a419472c8e311fcd4d266758cf31c064d2472450aba2fe2bf493d8bdb244a303c6088c0d215635e45e592b118b625f42d291df1d7e02e460192731eed4ac65e58d7917b645fc6528c6f1e763e3410b85ed17aa31e46d692971c4a39648328e671822303499f8c6125623272855cca522fe4a5c7128e67244a304460690ab20362f1c887931d18b64c8c6888e971ec238cc152925f24dd42ae5ed917f194a31bc79d8f8d042e17b45ea8c791b5a4a5c7128e5920ca399c6088c0d23de2f1c6308c9d06824ac299fd17f15fa49ec14491dea647361c57e8bdb22fe489477b929298b7399c5ed842313ba368c8e98b6f18b53a5e6888e6722fe2f6c6088c0d1ec20a9426788411cea2ce461d91d31b46316e68591a2a63b2f1c5ea8c791b5a32948bf92971c4a396473389cb17b61bac75f82e518d63b2c2768d810cea474c7b68e32a21f38841be8593221d406e5ea8c791b5a32948bf92971c4a396457e927b24d2477a958c7f31df238cc9588cf7178e291c73e8e1b005a48ac84782091c0634dc1468d5b1de94ac66d18dd71dca0a946988f609df31fcc1a08bc718f23f3c94a8fe69f9f34441988dcca5e72f5463c8dad194a45fc94b8e251cb241947338a471c622cf447f8fe7210e344467b92f31b994bf65a18cf31c9547be5ea8c791b5a32948bf92971c4a396457e927b24d2477a99dc7f3179637328bfcc791d46482472a8e511966399c202917f267636448f7921f1c664bf46dd8fcf18c24c4c6bc86ef0d1e3be48ef93271d3e3e3410b85ed1d3638948b3911f25621a346d18c471ba53be66c88ea31ca2482490f8e331b7631849898d7918023ccc7339249150630446068f8b20be41945758ae915da41740cd92b11b46312463b82a51d4e32047878fe91a7a3be471552b19a064ac27e7d1ef25fa30046dd8ea31ca2482499d921f1c66302c6c8917f1caa32cc2028e671822303463093131af21bbc3478fcf1f16477c5e39327203630446068b671a0645046c1884518ee4c7462d501b9b4631246238c771ba60a941bb8f611a5e406a627cd2721853f3e6308bd5180236ec728921f1c66364472a8cb3080a3884733924918223034832905d1c4a3a6c2f682171f1a3a7c5e58fcf181e30446068b8716ce340c62e9141189a313c6c18e969f9f320c6d18d9f1892100433289ff18ee3f3c1528a251d4e3d847938d27264309f478753139842307c9898b651d223862989cb411d46394473388cb1842307c96d858aa5fb3a8c7289209267647bc90f8e331b2245fc73388cb139638846108c1f18c22da430c925f1906367c7488e19122e34148a68dff0ffa2e7c635521f9c4219dc301921ea63f31e47c5931f1bd5472e33b91caa66f36045e586750b224cdc71951efa2fe3a8c72a8cb3080a47bc97e8dbb18064c4c10b8f8d18c24c8497e8dbb1d464c8c8f78e55196610146019313042e31845a08f8d267636447288e6711964cfc8c68e25223e1a3495393271ba63a7c59c90aaa54f2d047c68ea31caa32cc2028e511cce232c6108c1f0dd63a7c3a892e523a94bf68bf84451d464bf4991933b1b2245fc7518e511cce272c72a8cb3080a3c2c63c8eed231a085c7128f8d20ca459c88f8f3b242e28ac9408ccd198232ec6358e291fce36046c28311254e416c1f3834f1c9a32ba8f7d17f1d4647bc29d8c60a3df47bc6dd93231d464cbc630933f1d4947be8bf84451d4647bc71292fd231947be99191ef042e3e3479d933b1b2245fc7518e511cce272c72a8cb3080a31e48329167223e485c51592812466333465d8c6b1c523f9c6c28311254e416c1a7923aa5fb4bf46305323a2fe3a8c72a8cb3080a4c8c9a38dbb2656085c7c68c6124ba4c866bc868f264e3a7a9a3d17f088a4c8c8bf8ea3268e4c84630532397aa45fc7518e511cce291c9048e212492) (ReplayFast.packedGroup 6 0x2f2c57e927b181e304458d92031af21bbc34791df1d7e300c91f5203a48a202c8bf8bdb179636ec59e8bd515fa471c8dc8c791b5a303c6089203250a43bc8f58c031c4a3964579921302ca0cfc7fa8ff720aa3b149948ebf0dd602e46e98f7716721cb408a8dc91b163dfa58dd1c723723a348bf9225215649145ed8bcb1b762f5463c8dad1822303458d8d79269235e48e391b91d1a49148bf8bdb179636ec59e8bd5249231e46088c0d148e0b4492d8bcb17aa45fc63c8dad194a388494b8e251cb249c49098c9d1b224bca92dce51193a1fcc65682a51ec2345468891d32562389493c905d1fce33d49468e4b1b2207fc92d92b71b022d4c5a785971c714d2629f8e6721de47ac7328e511c4a32748328e590fe632b490982a51ba205944288f610eba41348278ccd1a2a34448e98fe719ea4d247068eeb24a63c929a4d17f24b63e0c6c084b3269239ea58dd1c723723a348bf9225215649145e58dbb167a2f5463c8dad163645fc91290ab248a2f2c6dd8b3d11964aec7288c9d0fe64a0c1528dbf1ec234448848c030682356c64a4b1b9cce43bc8f58e511c4a327472c87f31cca484c19f905525060a946df8f611a22442460183411ab6325291fc0b91ba63ddc61d872d247e3172994c2e50ea203446cb5349917632f2732c53f03fe223c732528397b636ec8e38c211822303460f8cad10fe3afc3a892e5227949fe8bf8a47248a36ec57e927b17aa31e46d68e251cb24ac493f9282a577291c8e391b91d1a2f5457e917f18f236b46528e2125764a5c7128e59256249c493f8c9ca48b4914630913ea5e71fcc9795245a38e46e4922934922fe36ec57e91c72372291c72e92ad194a4ca2922ce671cb94a166dd91c723722f6c57e920321de47ac8bf9284a40745fc52389cb242632449018e24a653484c94b9328a69345fc5ed8dbb167a2f5457e8c791b5a39f462d8e67194a4aec5238c6f252e3cec7128c611f1a39649588c9d042e23fc1a085ed210e2f1c9a48e1a98b7471c72e91b8a57745fc93d91df18f236b465292971c4a49a472c50ab97aa2f6c8bf922518f236b48558d912576316c5a48619248a2dec5bf913f1e1a394471287151cce396452389cb211a422c9068bcb19ee2c6c27691111d96474c6c08f6ca48b18645a48b6922fe2bf493d8bd5238e46e4746924523be40948498165067e41542c5813f1ffd316e95d844518b6318489f4c5ba38e46e462d91e722fe489485592bb238e46e46c88bd52296397262dce671cb9452e523917f18f236b46528e211c664a5c92f8cf71c4a368c8478e59187a452a98ecb6f2345479e8bf922521564aec8f38bc71b0e364457e91c723723974652931d18b64a5c74b9292a3cf479c95dd0ab22fe489495d8b49267e476c3cb926ea3b736448e38c21183e2d5c5bd8b7f227e3a447288e3f0e2a399c7068a4723b64442937d2bb22fe39f470d926f238e46e47468b4916d2364470692d3252a14fc8498eeb02ca0cfc82a92530b1549be64e920b24ba47cc93e8ceb19e63cec7248f8d10da49ba94acb4916d236448e38c21183e232c2c59059027e387a969ce511cce38847198a4725a5494e48b8ffea67f45fc91290ab25762da46c88afd24f6477c56c81a3162e399c728913f193a43f488452bba5764cfc9298c6119394cfe99f92bb22fe2bf493d9295168e47e294ad1df24a6318464e5253979636445ea8bdb22fe471c8dc8c791b5a39f470d8e0d24a60d0472e8b431cce32947198a4718de4a5c67b8f3b1c4a39248478f8d20ca396410482170bda380c1468efb252a3f9a95dcc61227d47e66c88afd238e308460f8ad923f22d5c89f8f0d1d224aec71f51f9a2fe2bf493d9253193a49f48fc9328a4a736448e391b91c1a39747338e33148e476e67b908ca1572f545ed917f244a31e46d690ab16f62dfc89f8f0d1ca2389438a8e6720ca396452389cb18c22d248ed880b0c32483484684ed179633dc67a91d322223f9c0af8f6ca3b742ac89f8c611ca2399c1688c211d222d5c8bf8afd24f62f6c8e38c1f1c7e476c48281a31d7e477c0fc8a9124a6333468a8e7123a5476e8558b5718423a448e38c1f1c7e44fc6308e511cce291c38a8f0d1c4a45fc91291db17f24cba8edd17f215644fc5ed8b8318de3cec7c6821715fa49ec8ef90fd23b542ae8bf8afd24f62f5491291c723723a348558b69169247bc4058619248a477c812909302ca0cfc82a858b027e3ffa8f7d17f244a42ac8f7879716922da48e391b91d1a2f5463c8dad203645fc63c932522fe39f470d8bf9193a482c8f9927d19d633cc79d8d5b1c923e349375325a68e4c9280dc53f1cce43bc8f58e511c4a32748328e592036399c7288c9d06821fcc29f8bcb16922da45ed917f182230346888fcf215e3734775903b044e33dc0908dd723a6423489a84691b35406e7f38cf52656059419f901b20aa162c7ff89171df23baa8f7d17f21562bf493d91df034647bc7288c9d21fa4422849cbdb22fe471c8dc90ef18de3cec7c682170bda31e48f58e2520ca39f470d932b19d633cc67a8e031c923f9c1468f1d90da4402812c61910162d245b491c723723a348bf8a471396232c846908b022a336c5d091a3204a389490092b6a04b2da45a4880b148e423466d91a30c32232c08a908b1742335c4e58cff18f236b487a8e591f8e))) (q (ReplayFast.packedGroup 6 0x45fc91291c7237231e47468f2525a63c94855917f244a31e452389cb162e2d244058619211a409466c921722ce38949009266962f272c5238f25238e46e4746917f244a2c5c57792171456338c66c9081254a42348478b2b23464adc5d1844518d5420658b8f25242e330466c8ccd14562bbc3b290ab22fe489463c8e7d1c4a419488f8f8b1fce2f846378f3b1f1a085c2f6908117921a3488d844515894b4e73392411c4a459c88f92d30c323972969ca2b15be2bb48e391b91d1a4904712906523f643bc733853f19fe4b4c5f08a2b15be45fc63c8c13181a13f480e902b1fda1a1c6718ccd199233046358cbb23a63f9c6c283111b0232f41a78e0d195e366c33d8d571b723d72969d1251cba2da45a4932b19ae33647db90d52045482e73b80b2a4bb2c6c8ef8b4723c5449656f8b3d211a422c66d8cd9025239dc7da8eb91c1b2dbc7e651e38eb2298c80e91e31fd92b166af89cb148e32ec9158d81197142068408b1a962f42ac8bf91c7237231e48b38e2524b63972955caf724cd484663c90ab22ce38946f5917f244a1abc2028e352492446482e921124253c968e391b91d1a42ac8bf8c0f18223c946bc92ab1cce49047288e25193a419488f8f8b17c2397448281a31d7e477c500814f1efa06846df8c031ab63dd294ad01d1f6d4aae79287972555478e66c908ca54342ac8bf92250d5e101471a92492232417493f9212a55745fc8e391b91cda4aac712925b1cb94aae79288ef03f242ac8bf922518f2459c7d98cd9255631e48b3928122fe447c5f091d320ca07e49198fe71c723e2c87a88ef1af249c4922822723be3bbc0989149829e3afa792d1c723723a34855917f244a31e46088c0d1e4a2da48a48f25238e46e474690ab22fe48946088c0d0492291c950927d193a478c5f08e0b252a12143b28b4916d245fc56c8c7f162e2b3c5628e0d04762b04892927ea52b477c1a08bc918061a347bb8ddb153e36fc7f184ff09be4bcc5778adf248a4a547c151e3919645fc9128b4916d242ac35784051c6a471c6108c1f223249fc2c59059027e387a950d2a10eca45fc9128f25169242ac63c8e7d1c4a41948b3911f26961a347c5928123c62f849388bc923a6327492e920b1a264b4c679815f197239228a4c53f1cce49047328e511c4a32748b3911f15da2b7c8a48adf238e46e47468e6521de2d245b492bb2212059419f84fd20aa04542c584011ffe3ae45af863d1fdd442656f8e650a7e2d24995908b19b204a47db8e950c7a30f46cd5149a2922d2467f86df0eb2433480e9108a2934d2c601868d1bb6366c31e9149265613f47f78ce31fd9452631e8adf19b633648a48fb6a213408c66b932aa57739945a48cff203a4084995908b022a335c4889022a5e7137c3468c031eee1cb4038900f1ac645fc8558be11c1648945a49249150631e474d85ed042e3e3479d8c6f15ee2be497984df0d1a300c7bb872d00e2403c5a488651e4e33ac8468d9102424bfc1989112a5e7418467a908d1b224bfc6c091c2a5433c94855917f244a31e4950917f238e46e474692f3257649f48558be11c16489488491df22fe2f845a488cb24e638e42428e9b0bda085c7c68f3b18de2d445aa8b7d1702479c79987db02de2d248e38c21183e356c6ec8c071c5633cc8494dd997922f848bf8c0f182230346ec8c951b361cb46cf8dc909be3c5c75f8a011ef9479e7588c9ea5433274728927d1c4238949509166a12732647b6c4d3227944268bf8765244a2d245b48ad9162e4a14706caf724fd38e65f08e38a577471c8dc8e8d25e62f84124876522fe48948558c791c4a43d4832916726962bac5768adf2502474c92292bb1b02089c7f38cc1237b33d48de52bb86822f846098c11181a38b477789131d0e137c81d8dd71f514bce4658a4722fe48945a48b69215633fc35784051c6a492463c9119223e389493f92132116423408a905d19ae24446f58adf1f7549fe0ff888f256d3c968e391b91e4a42ac93f92f3257638346308c9ca57745fc855927f17c2382c3b2922518f2477c58d8ad9168e31fc8b38acf1c4a45fc74d85ed042e3e3479d8c6f15ee491a792ce671cb9494e3e18cc91fd938368bf91c7237249c492d8e5c9c7343d4932527186822f248bf8c791822303471290f522ce300c3468adf248a376c7bb872d153e36fc71191891ba213fc038918b9082462c5fb80a2a5e749fc8e391b922fe4bcc938925b1cb94bce8bf9225167a42ac93f8be11c161d9490191df1c4a2b648f59284a4b7329494b5271a2fe48948558c791c4a459c9388be122fe4a048e98b3d238e46e41a085851cba2f848bf928123a638948328a4718f2388492d8b792472367c7f384df044e3bba938cc6119394bd65f08c13181a344c11392f4a4b72f848bf8e2521ea31bc79d8f8d042e17b48328e7d1c3631e47108da3187a367c97e8e4b1c9233dc6758cf51c66380c7f3874d10ca21b473a8c69269338bc26751eb95ee4992942cc7f159e491a705d2491506417c8f48aef1c15480e63c906522ce3e2c984527fa38e46e4855917f0d5e101471a9119223e389494b8e5c9637477c5a3930ea48b30546379260a15745fc91291c718f236b46108c1f17aa42ac6dd924516362d5c89f8f0d1d22394471287151cce396452388ff1bc249fc71f4b1ba2fe4894855924517b6) (q (ReplayFast.packedGroup 6 0x38fc9569270963749d489f8e511cce1d948558f0d1c4a31e48b3917f1caa382c6108e9116ae48948e38c1f23be2c6c952917f244a31e485592751e1a38948b3913f1ca2399c3b28e551c162c6c6bc91df15ae47cc79d8f8d042e17b488f8f251822303490892611b2231dc6e88c610eba02ec8a48f82a54b220c71f5275a2fe3c9485591c72372303c6089275254a389488f8be124ba300c3468bc92236291c73392a11af2374c7bb8c3b0e5a2a7c7f18e5d1b921a3c8e88ebea543446c19f9055148e399c29f816522fe3c9492e8bc921564a94712911f0d1a300c5f09275238e46e474692251b762cf46078c112542471c8dc86eb1cba3afc3a892e51ffd4a866e98f7718761cb46cd8e5d1b923c4c6c587511efe3afa88dd17f1e4a49745e490ab254a389488f868d1806446c9508aef17c231bc79d8f8d042e17b483292251b762cf473e8e1b18f249c6946908d1fce339c6758cf31c0649c4724525da54a38948328f8b24ea477c44192a1254a38948328f8b23be2b5c88d927515de45fc9128f251b762cf458d925d0dbe1d64070901d247b48f475c511ba4ea45fc88d9224a54b49d49508aef238e46e4746917f244a3c946dd8b3d24824a94523908d2116336c66c8129242a4ada93ad2a115de45fc9128f251b762cf48558e7d1c3631e493a8be124ce382c6378e251e7641947c682170bda49fc935927f22fe42ac93a8be11c16471c8dc8f25181e304460691e31af22c2c8f18d7924fe4a84577917f24ea2f846378f3b1f1a085c2f69267238e46e47468f25181e30446068ad7242214fc7338e5d01763afc0a786131efa1e546e88c771b06161424e91d31b3633246858b671cee3f32585d1df18061a345e48dd31bb63ddc59c872d153e37248098dd109be31dc7be8d830b0a3afc8e99235103e3972935cc9d1ca2399c7108765148e49ac946908d211638cc7f38ce719d633cc6b681291c0639246cf886502660a347b3829d1d063bfc8ef8a8716354b4e17a92fea4232b5c712906515de45fc79292251b762cf473e8e1b18f230446068a47248a4a348468c771fce33ac67982a51c0639247038bff051a356c64551e3a4fe49d45f092a115de45fc79292251b762cf48e391b9181e304460691e318061a345e483411ba6376c7bb8b390e5a2a7c6e490131ba22e2426f8c771efa360c2c28ebf23a648d472e8751022a19bc4f291c31d71478e93f917f215649d45f08e0b25422bbc9128f251b762cf467f91df16362b5c36f875914c6478c80e908d2422422a8e1cd0b1fdd48d673392351b45484666b8129027237bc5ca8eb8a4ff49fc908917f215649d45f08e0b150e477a796d17f1b0616147f692899992474a93fcd9122fe4a84577927524ce389483290ab17c2382c5768aeb238e46e4746922518f2300c3468bc924fe45fc93a92251c424a24733824922fe2f243468c031b224a8457792671c4a41948558be11c162bb45759225238e46e463c83411dae3ddc6d1872d03fe00b47968e3309be01c48e192fea5134a2464e527f9ca2397464e8e65024207fc44783411dae0924888819d1eee137c03892ff0e5a470e8078d810662358c7f38cf5238548468bf90ab24ea2f8470592a1238e46e4746922516361d947338e651cb949d69508ae915de471c8dc8e8d22fe48947928dbb167a42ac67f9249223e41747128f8b24fa490464e8a4724ea477c56b921122fe489495091c723723a34855911f1c4a2bbc92d927f1cb94846846908b245a335c09481391f762e5495b5275a38e46e47468e252482291c8bf8f331e4a48946dd8b3d18f22f241a0927522fe496c9508aef238e46e4746922524fe397293ad28d211a3f9c6738ceb19e638ac43692751de94a868e391b91d1a45fc7928dbb215649245418c7922ce417c712927d2482496c52392a1193a484496991c723723a3463c90ab22ce38949208a471e4a36ec8bf927d24b64a8464e92111e66489459e92491506300c3468bc922364a34846906119ce33ac6798f2724e238aa969d1df22fe3894955926715f2491a938c28d204b21b478052f3982a305c7c152a198f242ac8b38e252482291c12492491506417c6f591c72372304460692a125e645fc63c90ab22ce37ac9508e252556499c57c9246a5e7477c601868d17920d046ed8e5d1eee4bcc8c4872c962f20cc3a88d96a54338949208a471e4a36ec8e391b925423972792d0ab22fe48948e38c791842307c7928b57227e3c347488e511c4a399c8b38a47162e3c9489f8e511cce1d948558f0d1c4a31e48b3917f1caa382c912902522fe3c9489f91f31e763e3410b85ed1caa39447338c7921563c3471291672502474c5768aeb148e09245bf8b7b223e41945bb8b71244a39f470d8c13181a49c459e92d31b062c2c79f8aed15d631e46c08227237a3f9a79fce2d099e38bc79f8e511cce364497a8d911ca2399c38a8c13181a090c63081211dce3a646cd874d1b3e38b426f8db90eba3d5a97ac68d18060924712906519fe31e46098c0d25ea3f9c67a8fbf199e08ec7788d8120793cfe946908d1fce33ac6898f3f1c054b4e59e8adf148e39f470d8c79182630349198fb31fce333466c822721c6421c7018d6d1e7e21940cb896d1b7238b447191890d1a4b4a812cb1b0512477a58bce3f242e33646388c60a5a7137c8074f25a156) (ReplayFast.packedGroup 6 0x486c85591e5181239f46888d3f1b4e3ba46c892df2396317464e8e33188e312463091bf16d24864724521b9fce486c85591e51812302c69e8f0f1b5e3ba46ad8d98a4374a6c72452899ca2327495f907d1b5e14cc6948ee518b94b2e3f992caa433031c90c5255a156302473e930d08a63922986c86d1dfe163c7b951e5a3ca4c348bf927b1106477a8e7cad717c245fc6bc897d140e453c8e7800d073a40ec78a925523a2360c8c492891f65473e5768aeb215645fc93d8c791902473c7f3527b9f1649ec90d906515de499c71252898cd24a22986d17f261a43d4955927122fe2f845ea8e0b248e477a87ad17f261a2f845ea8e0b18f2389487a9166a4d33fbc75c530da38e46e4746917f249231e490d91df261a45fc90d91df238e46e47468c791b5a49a48bf921b249231e49a5917f24363cb48ef534ba69645fc90d91e123bd4d2e82e90f51bd549a69208e2524d23962986cdbb261a471c8dc8e8d269636ec8bf8c791b5a1d949348e591c4a47ac58d534ba4824982986d30d15ae37ac934905ca4c331e46d68e2524d23962984d0c30e692c6e59f8b1b159a491a8f9c54307a63ae27ffd055060143d65768aeb248e477a8a7c6af080a453a796c76515b245fc8e391b91e5a389492d91eb1cba2d2c63f8acf248d3cb663c8dad1cb22bcc5789246a61b45fc90d91df249231e488f8e2524821d9498691cd22c5480e2a1840102294c062c891d2a32b19d44c58ecaa3d72f6c8f551e5a15645fc63c91e5232a35e49808be117aa382c8ef920322fe4c045f08bd51c16477c8ca90ab238e46e41448c0103363cb46bc8c11181a0034392903b1e2a43d463b4f2da0fa4b7c1b78e5ca407327493e8e2520ca459c5758aed15ae0a24901917f18f22f5493e8e2522ce39447338be118223034006903b18ee360c7d98ce31992474c3348da31f922d9c63052039902473c7f35301a6024652584cd83084627746d191d316ce48d2981d0ab257e4c0a8cad1c723723a34855917f18f23044606919517c22f5470591df161236ec600819b24061d9436f875914c6399c92090211ca2389464e916715ae3cb47ff8c7723e60a92901d195161236ec8bf8be117aa382c8ef92031c4a4aac93892469fff2cfc8e391b910fe397475f875125ca3ffa584d195238e46e474690ab161245fc8ca8bd50eca4c243b2917f17c22f5470591df15b242ac8e391b924c24b7c72e8b4b269638949559284a613327493e8e2526963182584ce671ca2327493a8b08a3e73a9c83e9275886243f62948ec8a32b45fc63c8dad2436477c8ca90fd1b76471c8dc8e8d18f236b493a917f2436477c855924918f21d948f9930d257e37ac8f0905ca4eb490471292751cb1465664e927d1c4a49a472c4b2da0421d6287ed17f2436477c63c8dad21fa471c8dc8e8d18f236b4596917f2436477c8559249238e46e43b291f325be4afc72e931f24d24172596d2411c4a49d472c50fd993a49f471290fd1cb14796855917f18f230446068d9123ca2f845ea8e0b23be2cb46bc82891802066c83e800d0e4a40ec78a8db918ee360c87a8c9d1ca249f47338e2520ca459c56b8fb3199233048e98fe70cd239d46d191951c652cb68bf91e517c22f5470591df15fe36448e391b91d1a42ac63c8c11181a2cb473392411ca2389464e916715da2b5c5848dbb261230040cd86df14c641f47fa8ff71ff23cb40068ec5207631dc43f8e5d1d7e20cc3a88b1718be2e6418f9094a1eb35e45ea8be122fe471c8dc849d1fc6474475f80bb1cba399c65292971c4a45fc63c90f522ce2b5c92251d1981e304430991d0a4a72bbc9334b09a2fe2f845ea8e0b23be31e49208e2522ce2b5c8328c13181a2c245318f2d24a6474c98c8e2d027636e43ae8f4f1eae256c26f92c31d912c265ea92411c4a399c8e391b92696397298cc22726312cb68bf91e517c22f5470591df0eca2cb43b2917f23ca2f546c89261193a49f4712934b18c12cb66dd92031c4a4aac9389246a4c345fc5f08bd51c16477c56c8765238e46e4930925b255639745a59284a4c345fc5f08bd51c16477c56c90ab18f2304c6068e2521ea41948b39245250230040cd91d320fa1c946dc8e2d044e4c62938caf924cd2c6e63f8acf248d479698091e4a60742ac6008bcb182230349815301a2fe486c54391dea3cb45fc90d91df18f236b48f2917f2436477c6c891c723723a3463c8dad23e6490471293011cb1479664e927d1c4a396487ecaf315e2491a980caf315e2491a648d1051b4d47ce8e391b922fe486c8ef924918f21d948f988cb0eca471c8dc917f2436477c9248c7917b62bf45e587f324ea41746488e2524fa496c72e8b4b26022b6487e8fe723ca49928f9d11f1c4a496c72e8b4b261e37ac934905ca60342ac8bf928318024c0293ad17f243649a48ef521ba4923e2c90d927a9e4b335c66a8fbaa61b4924574930d261142ae8bf91c71cfa386c63c8c21183e48948558f251b762cf493a8b57227e3c347488e5123e638947338f3b20ca447c5238f8d042e17b458d8c030d1a2f24938917f1e4a2c6c5e490ab24ea3c34712911f0d1a300c89f8e511cce0b4463c91670e2a47cc72a8b7f16f62ddc5ba8b71244a33fc6088c0d0682376c7bb8d9b153e367c6e88c771b06161493091d3165a2c247df8da519ee36049699110a4e3)))) (q (q (ReplayFast.packedGroup 6 0x40ec78a8f771246486c77252559b762d048bf8bc9215630246088c0d258e0034781903b1d063c547bb892324364954772c0b91672453c76ec81f094d31668e38c21183e35e41a086eb193a453c7288c610ea2399c5a088cb25ca3a4471f5331a38e46e4998911f1c4a45fc92d8c590f2e3972998cc59088a31648bf93311c4a496c76e533198b231e46d690651cb245fc6bc91e518f2082c3cb914f18c2327499892991fcd49965ed8af924c93b768e391b90f2e3972998d0ab257e2f1c6048da7001a3c0c8a14c59a38e46e47468c791b5a31649208e25223e39649988edd238e46e47468c592482389463c8dad1cb241947729331238e46e47468c592482389488f8c791b5a396473391c72372397468891e5178e407c39285f921853b967f38af315e246ea76ecc79238e46e474692411c4a419476e8fe715e62bc48dd51ed9e1e3ba46cc5219a156302469e92191b5d3b7673391c7237239745b48e67238e46e472e8d1123ca2f1c5ed8e511d1a490429f90ab181245fc73e901f21ea00343928f032076430c64a8d8310da39245a291bf13ba366c8e983d31a16162c65cd0551f953a4e8558d41239636ba87ad1c71842307c09f913ca04334fc5e38c09095a09f48998f72a03f42ac69f853f23ca30248e391b91d1a369c7748d9123963a547758665232a285433a8687203e4084919cf0925132e6c6ff5331a38e46e47468c592482389488f8e671ca23274998834123c94cc699890ab1ca2327495f91e5178e30246d3800d1e06356c64a5331a38e46e474692411c4a31e46d68e5915e62bc4632cc791c4a41948dd8fe698b342ac8f28c09249231e462c8c6517924cc48f2917f238e46e4746928918f2492462c86af080a38d488c911f1c4a496c72e8bc91e664acc5b48c651196272c8558c091456485c6719233197633348a7921d1b0202e469f90f51e9232dc7bb53319bd64174998800d1e06356c64a533198f2492462c933123ca45fc8e391b91d1a4a2462c86af080a38d488c911f1c4a496c72e8bc91e664acc5b48c65119642ac6048baf175a34fc87a8f0f1dd2325454f8f031fb6324c70e8f8d2156232c5b491c91c5634f44e591e51812357c8e391b91d1a302c8bf86af080a49245418c7915d24a6494e90611b02164487a8e291d26344c5388cb8a6634a6490e4c65a2fe316488f8e2524b61abc2028e35223231e492492891196272c3ed91e5238e46e474686eb1cba453c9598ce31bd641741728ecb18d61a9c4d992b700d637fc3818c6499c74acc5b489cb1456485c6358ce30fde450495b4f699c523e32694cd011f75421684292990e4a3f9c68890c2a10b2f6c4e590ab22fe31e46d690651cb20b9494c8fe71a2234fc6d38f611dd23644267908498b347945e392891196272c8558c0922fe49248e391b918f236b462c927d24b649e472e905d1cb234a48e391b922fe496c72e91e5178e2f6c46589cb1d1a31e473685f912b63da439290c31a2a4cc48e98edd09da4acc65d4d299a5200347818d5b192934a65b48f33178e42ac60491c71842307c69490ab181234f46d78ee918ba311c6248f689a5338ac5a28d291b2247b262cd1e5178e4a248558c0918f236b47128e5918b23b940068f031ab632528dfcc11181a108c61d8840a3db3db42c54d29a15636bc83e8d271a5214cc62e8423187647b2963d0ab258e369a7b4d17f17b642ac63c8f6916d23ccc6048d111b4e46fc6c892669ed33f9c4f68edd18de3cec7c682170bda3a6a990cd3526414c065e38bdb22fe34448618d8313ba4c047604ee59c4a41945e390ab181231e473e8ee51c923da4963929b1fcd3da68558c791b4e4a6c7f352c7a15630446068d111a7e3ba462e8c4718924b1c4204ee5a15630246058c791a7a36bc7878ee91b3221b47725219978e42ac6048d191a7a3c3c77484ad18ba3ddc6238dc698b3389483291e5178e2f6c4e590ab181245fc63c85f90dd6453c17292991fce344469f90c31ec21c942678da71dd23644842cc5d1d964d149804ee5a5323f9a8ddc15723754a268bf9289223e389493e8c9d24b642ac8f28c09238e46e45e483411cba2da4772800d1e06356c64a4ee5a2fe447c712925b238e46e472e91e506822f2435784051c6a446479988cb215630247468ee51b221b4c218852924424214712917f1e660eb446590ab181234fc787827d1d363c9c2f68cf1042e3e3479d8c6f182a305c87a8c95153e36fc6dc84ff18b23b3c6838d81142a3d92842d085215630247818d5b192942168428f0f1a7a4862772ce2522fe3ccc85591e51812471c8dc8e8d20fa36bc2998d291a7a35047728e2b24422d14063858b0c4a1bfc95b5219a43238aa842c6f10bb2029c3148c792492487467e911f1c4a0eb412490ab22fe1abc6078baf1842304c5d68ba904fa3e5479390a9210a305460b8e1d1ed23b3c7c68d811e76416c54a8cbf1cf543d64369267a39238aa90dcc0f1822362c3a8914f01723dfa62cc6af080a304c6068f3b1c5231bc1138c151c594a268f2917f2512389493e8c9d21564afc5e38afd1812304460683410fe64ba46db82a51bae317462c907d001a3c0c6ad8c94a51331e46d690651cb2479463c9289001a1c94781921b178e42ac6048d11218617e46ad8c94a4374a647f35289a1564794604928922fe49e44658c791cfa) (q (ReplayFast.packedGroup 6 0x277491a8e28a39748247518e511c424aa430c8f8d1796399c4e58e551966101486190b10e4a3a1c6d78ee92396317471993010cea2faa960d2bf18023a9c96092e8a5734a5c63c8dad20ca39647c5858923bd493671290651f1631e46d68e591a2234fc73e8ba91ab6493488e8c7b2572392294ccdd5152e36ba963cc79212e37ac5758aed248d425e93291eb248d4b1669f8d5b258a3d22980cd8309da47147144e3f95961822855c82d24c32db485f517f9826303408682271c5942165799084a693304c60682271e924d24716508595e2491a94bcc79252e3c34712908517aa459c832917f24c22f24842868d21563024640800d1e06356c7b9517f9fce2bb457591baa6070cbc7d95085a4c24a5c89f8e511cce272c7868e2518423a445ab91c718f236b460f911f1cb24214981917f210a36ec94b8f0d1c4a31e46d68e5915e62bc488f8afd24c244fc6308e511cce272c16887db18423a445bd8b5716ea2dc48e38c1f1af20d043758e3f229e0b943a880d1265231d476289491fea08ec38d930113da330c7609133212d4c0684292971e1a389463c8dad1cb22bcc6dd913f18c235e47288e670fb630847488b57238e307c930917f068238fc375914f15e20b94068875118ea252411d911f20ca42ac73e8ba91fce40842328e48a6074c0c9808e3ea2670e8c75750219a7e2f1c604886d204243e47879133001a3a0c986508598f24a5c7868e2520ca447c84292c71fce36b494c8e58a58f49845e390ab18124a5c89f8e511cce0b4472a8c211d222d5c5ba917f238e307c68892c70e4a430c6c187f313ba38fc91d91d2a10b498494b8f0d1c4a447c5e38c791b5a39648558c0920ca44fc7288e6718423a445ab917f238e307c6bc83410dd617e471f9085229d498694b913f18c2394473387651e1a38948328c211d222d5c5c1917f24f6471c63c8c0f1822303460f91df169649845ea9167263e2b5c9878d79239e02ec71f914f248a2f9a930d2971e1a498291dc59124754cc618a87faa52f4a5c9988bd522fe49245418c7923ca4aac9389253237641828f2cc79252e38948328fe726622f548b38aeb15da46ea94bd297266242ac8f28c090d1a32040068f031ab63dd2772cd1f18f94a5e8f291c723723a348bf8c21183e35e494b8ee51b762d04375914f0ea2338c93e924111964b9482c8e1e99c74cc45ea8c791c4a41948b38aeb15da338c8f2933117921a348558c09190200347818d5b1ee5338e8dd8fe6a4371d445a091c71842307c64e8e511cce232c9728e911c7d3b9694b8d7926622f548f291c723723a348bf9249150631e4772927d24824aac9388341193a486c375914f237641845778ce2a437479499890ab18122f243468c81001a3c0c6ad8f729dcb31e471290651dca3f9c9988c7917aa38948b38aeb15da46ea772d331215647946048bc90d1a32040068f031ab63dca651c86d20e54a5e9988bd523ca45fc8e391b918f22f2472e8ca5252e3894832916715d62bb4651933123ca1a348558c09190200347818d5b1ee5328e8dd8fe69b7b3a9c85b528b96da451a89ed1c71842307c34b913ca66347948e391b91d1a45fc998928b1b7a447c712927d2482496c4658ca31cb936f694591e5266249248e391b918f236b46de8e511cba3b948bf927915e62bc499891e52516471c8dc8dbd1cba486c632917f24f249547ff93169dcb417472c8e2523fa232c0b7917f24ca47ac7998bc91b7642ac6048c7921ea3b9400692c724324a447f34dbda3ca45fc945921b18f236b47338ca5252e272c7128e5926032bcc5788e2520ca31e498b91bb1fcd4c5e5ed8bc9215630248bf8d11258e00343928f0321863ddc6c189dd0172474c8a78591098a4c5a945d21b22fe4cc46dd91e5238e46e474686af080a38d46bc86eb229e4a2c980917f249231e46d68dbd1d2636f48bf8af115e649e46324e93a0ba39647f38e2523d649948dd5301a232447c712924124b6232c72e875121ea4acc6ff4dbda51645fc8f29331238e46e46de8e5d1b761bac8a78751168235e463c8dad1842307c9808d11266236ec8bf91e50dd6453c8e391b91b7a39743a88b4117b635e490d8bc91d1a3a4c29f901f0e4a430c6c1842313ba366c8e983d316ce32e478953019cb238948fe88cb25ca416470f4cb99a1632e2749cdbb15e61d445a087db11964ca49728ec520a213ca6ded17f23ca4cc4375914f1af2486c5e490ab181231e46d68c11181a399c6529297139638948328e5905ca36f48bf91e50dd6453c90d8c791b5a329494b8e251cb20b9473389cb1af242ac69f8e9326021c92749ce671396388485591e518123a4c7748e33232a367a6decfe713da3b2c7608d911b062e3c9748da3054a36f2945d17f23ca4cc4375914f1af2486c6dd8c791b5a394493e8c611cce388471292a916821d443ed89cb119639646ff82e501a24a2c3818c74a43747948bf93311b76471c8dc8e8d18b2486c8bf91e5266236ec62c8c791b5a4c0c64e8e5124fa389472c8c6115e62bc471290651cce232c8f28c7924aa46ec7f3521ba23e389493e924124b6232c72e8ca39e66447c855924918f22ebc5d690f51dca324c6518d3d1a7e38ac4cf921c994700345e48dbb215630246088c0d1dd23c3c2568fa51eee30546514ee59b762d048bf8bc9215630246088c0d1e06) (ReplayFast.packedGroup 6 0x394292ecd3d1bf545265a08ec911964a7c29d91489b8b371474f51498b1637fc5b38b6508023aa2952cced2549473e6a48d111796473a908c49d1edd4cee688933aa54b266479c52d384ca0bac8be52678946109c8be4f8f8ff21df47f84e6b96f62dfc7358f8e9d87003478a8f7c9f1f3e3c5ab8ec31ca6499a92bd2570b7d42b68008ed121594cde99b92f2a587044404d9162a63341744f18dea98b730ec7ee50e387be316c871509597a63d625cccd811e7610141bc859120b638a45288d131ea1317e5e587f326713fe630d9076a673344499c90b0a50b1abc2028e3523c231bc5f18be5190a45547058e3b0bd92c6e71d85eca2ab455455b8df6a3c343b47128e9b1c7617b2705cdad1c162bbc5748e9b18de38945f08e589e5b30e4044873ca433300c90c4e0b9c1631bc57a8e9b269738948794e0b97b6389c8b3529b997e464c5ef8bdd253532fe5ec8bd7253745546395267983a387a879d0f31b592c5e05d8b16a49f493c76f519584c22f246018e16997304e46f7501f9cce3942749ca791bf6381c83352918fe6313e64a8ef5189e2a7a783cd81100a492c78350ad9d1231f406690aca433098469e8e169fff2f2c68a89dd2185495692a8f72a62f2f241a08c94a4ab3c0c69f800d1e1d31966cd802d1dd53e2627484651f114b5674592d51fc9338e5768aeb24092ece5d98f52a3cb388c3004be795d23a2c92652459796108c61d91cf97fa42ca987c6cb1e154c7e5e58d11180234fc30d91d90e6a375474190c3152e108c7748fa4a18b334c8625139a2724bb291dcdf325d94c066d692d5a272418a962cbff259b255430d8c8aa3b32554645524d9be63b52947cde5191d32465328f88a5a3344c1138f48a68719a485b52e783623a52970cceb21c53c2e1b88c7ca66f1b4c75a4ed392aa3b4a98dcad51f7547fe4aa8bff0a26186c8ff8c68a12f3d541958f56a507399c1688e711d56341c71952eb96e22ddc7df52f98362367a97fc68d1792300c1a08f771b7e13fc97f92f91e9d4bb68318c88a04b350c8125249a10e316e39d9088a3fb1de46018d431c2d45fe6018ce719e6377c7245155a2aa37da95cc779193632dc7b94f2b9d163cac6f68dad1bca386c8314deda2aa37b2963cdf322454d266899348a3974a5c6088c0d239636ec96392b922fe389478691fd1196316c963917f17b632cc20292b91c4a47f446591cb1b764a5c9248c211822303460f8ea31d3617b410b8f8d17964bb47518e9b0bda085c5e58f8d1b764a5c6088c0d11d204448c6913b25820a949758c60a5db41747c591df12b217dc59f913b231a4b041528c61195a35e443f8e9f0ea24b949764c5ba4f649f492d91df179625642fb8b3f193a48949608c5b054a4a0c6bc8caca58f472c92492c7252e492463c8baf175a3a8c9048e551ca2425c75192091ca238848e58dbb252e492463c8dad26363a8c8e58dbb252e49245418b13266e2f2c7518e512412472c6dd929718f2304460687f31e1649245418f8b1fd241949708e249e17477c2518c611e164b7c60092c1054a32b41108c3b18ba14cc83e8725218634447f390651c4a3a6c2f6821725ce3e32785cea318c21fcc5e58dbb1e1631e48c68eed1c4a085c8328f8d1fce3444857903b25ce494299bd13b0ff20bac8ef8f8b1fd241946888e251d3646342f682171f1a31849048ea31ca238849548b411796399c4e58e551966101429d933725b24c4c5f58b671c66360c641921f1ec24d0a98dd05d1cb23e2c7f38e2523be34449708b3f22760d9428e918d18022f2c63092a9262638cc90f92d91b4e2d9c392931b1b45425e88f921d1f3238946e1909724123a8c728929724922a0c574905f23be128c3fc92d0a12f41747c58deb23be1df421392d0a58f49ec8ef92c718f236b484b8bdb252e31e493c84a30ff23894912906518023f9c6888d3f19223274728928f238e49346c88b0918c149366008da7152e40bc65a924ca12f396484b8e24a58f447c71292c715e62bc492352c7a0ba4b1a8e3d1c71842307c8ec528f98022f2c6088c0d218642bc392903b1dd24a3c1104c919a222f2c3f992bf19214b468c6913b25be30046d3531b8846430a8e5d1cb252e492498d8af115e646ea98dd05d1f161c5c8ef517fa52e492463c917f252e49245418ae90b124c6a8bfd05d1f1637ac842c66d23bd472e9248c791b5a472c93d91df210a417472c92c71c49472e94b8ea32412394471091cb22fe472c7518e511caa48247999297249231e46d68baf175a31845b481a325a242148e552d1a0ba39647f38e2525a23a8c9048e25169639447998e2117961fcc96c8d9123064b348c652d19bd63e645758aed084e370c8c692df1b4e301471582230d4a08ea8bfd13b06ca31845b48b4b25524b628e5cea31caa32cc20292091ca2388494b92491506477c7c58fe920ca41747128ae916263a6c82f85ed1a22085c7c691cb1d4648248ef8f8b20ca389474d85ed042e3e349248a8320ba2ba482f8bcb1a22395465984051ca2399c6c387f318c242c47b08e87054a45fc71492d11d4648248ef8f8b20ca389474d85ed042e4924541905d15d2417c6888bcb0fe6430c0cb87a918c23ccc7288e211af221fc962918d23064b52968d1bf1b464b4471993151f9d472e89d82eb231a34fc6308b69255230048e58d830846))) (q (ReplayFast.packedGroup 6 0x48a472e8b6526aa39ac5f28be31cae46548dc8e55222e49b4914813f1cb946568ca91469cb738ec2f68e9b1c4a4cf455b8df718e632142328e491a8a221c1308ef4a32b07b48ca8a65206e036a8cacc1b182a35c454d8c76a4b3310461f9258a6bf46e46208c3f1caa445c9368e8d244248a472e93551cd62f945f1935f2372310461f8e55222e49b474692212452397475d8a651cd61ca48a6535f98e6455499e8e251d3617b471d8e571d7623048a653698c4a10043fd535d9b3618946cf5355a372395488b926d1d1a48a473588cb0bfe310461f8c1b183230549aa935d14ca4da49108e5d16ca453448b8d71077e38b46dd8913168240ec63b8d790682162c47d9056a6d34d7453293691a8a351c9af5369a6d236e460c8d53182a3d64689935d14ca46549af53699caa445c6a98eb720b2310461f875d0ade13bc9b48c0926ca4d8c72d5369a37215bc3ae93551caa445c93692291cba2d946a9935d14ca3adc82c85ff182e30549b48c2b132232c46c8936b032e4d6a9b5d1c920ae0d047a653698e6a065c9ae8a651bf64d6c9af53679c92301c6fd510b96ca29945f08bdb221603748ad8e25231a48648e4510b830a442a5d8cf77176232529b2ccb118563cba9b1cc17182a0d047a653619b56119472451c99e6639ac4658be117b614ec8e48e2b01ba456a9afc4651e662f845ed8e2b01ba456a9aecee123723ccc72a91171d6e4d5482c926d1d1a48a46208c3f183230545f28be317c22f6c7ec8c731a1e1cd42b7915512264cf47168d7126ba48846a98f591a4e344c90e899f1c56301c4c88ae7186a3d7a9aed1b91cd6453472e535b9a261de47a45359839e49829abcd0521554d5672a8ebb222d442e7708be117b609948855353830a4a32885c2eb22154d465f08bdb231a389406e915aa69f1de465e534d983630545e48840a4db2d5c75d533d9b5a2f845ed92229cd73cf48dc8c41187e3b247358e8ca61730bc300514d96ca34148a652b596760c6c952532d9a821b4c6d753419aa21d346ce8f1f8e663cba8cecc01233937b67948dec9f7336b477c8e1b20c547a68f491de98a739fc72885fea66b2f9c74591389d7f2aec6fc8c7322aa3a2c98052a3980a34f46bc913b193a49f472a8e251632472c88f8bc72546318440f8ebf01723ddc6e9872d03e2370c61d8ee920254a8e3cb8c60963349ec6028d3d1af2066c787800d1e062c641b78c609633477c3468bc91eed41c66028d3d21861c947744e5396ae471c70991169c3f3cf475b9117183e387a8dccf3d2372445c7298eb6a2432f847708bdb22ad325e5418ee19e663b8279ecf3d1e763e3464b92c7a2424b1a55bcab51562299455b9070a3ef3ca46f691f71e52210c6f651f78e8a454a999cabb1bf2452a836d06d01b544168828edea2e72d5c8b94ca99a3630e482250c995da2bcc883d10721e53be66f28e3b1dd92c6e58d8e591d363892709ce1320ae44d660e8e909b9b247c7c15347866231a2695cd2b18f54c966768e10a2c70bac1329162a46f2dbc91b501b9f76083c79c52e78a7e31947758c3d25cd3a066858e0ca417330456f844513da28ac9058e809e0b3c1413551ef97920d047bb531991d24c62856c6e121594a465e38c072521463e675918ea65f31a46c08bea97f333dc725908d005a3ae280ed01d13d5438e67590e2a3f3300497a526f9bca323a595cb2b1fc94cfe5e391fc9bcf4c8469a8de6a49b08249264e0b996a4852942cbc70ef2470274bcbc72431445e88b8e971f1a4a1479d4e979d2e2f745ef9117190a45547459300996f3de465b8c9aa22f3a5c35784051c6a38ec2f691171f1a3cec7058aaf0d4a37b45e48be118de3a6c7128bdf17ba4554639912315de2bfc06e8465224e47f47245117a22e3a5c9008e8b1792379470d906317be2f748aa8c7308ca323c8fe80dd1fc94a5694a9086a1ef066c87b51178d4a3caa595cdf320c53a5e74b92851e763e3455d8df9190a2cac8aa4dd996da3eea970cb3d25c13a5e35784051c6a38ec2f68aaf1d2e382c6ec91170d4a37b45e4933f1b563a6c8fe84651c91476e2c88eaaa67f2abc7058dd918de448c74d933f08ca392288bce970d5e101471a8e3b0bda445c5ed8e9b1c4a03748ad51178d5e101471a8c6f01ba445a99fcd43180e1de435784051c6a31bc88c8bc71c2d4a3e53c89911fc13a5e79d8f8d17ce3a2c55d8df924024554639913901ba4b5474b8bc723fa1194947529391fe493274bcf3b1f1a480455786a51bd9452e8aa8c84a1ef300c130861b1a7a43da78bcb690f2e4722849cd31216d376635784051c6a32fc88c8c6f17c62f948f3d15518e549ce40c8c0317923464130861b04d6149c7118fdd0e5a256c78851099a62430a95dd0df01393a3e06882e51d1d32be6ea801510323c4265ec8191ee92ee65dd8bb904d52b161be85931d713b0624c89871d812e8e5ff907698b7059419f90cd1669420639a8c5b2101468e251908696573a2c98050819baa3ea2900ce8b260140f62898c0300e210fc6a191fd0c36377c5fa83ab1c46403c62a86009dcf344460491bd25e9485669c9214a5eb34fc77451bd979600343928f0321863cfe2fc8c949617407c5238d9f230636528f1cbb918f549ae6fa8bbb18f549fe4ee815f267148563658c7aa03b388c1d552a1980e34f4774511b8e2a) (q (ReplayFast.packedGroup 6 0x4adc72e8b691b6a3b8472a8ebb256e2f848e58c071a322f6c94b8ea318f24b0c8b1921d244a3bfc6a1886d18162f2439a8e83204a3bd4006895b1c9a3c3a6dacc9d068236d45f08ebb2396301c6108c1f1a7a4d8c0068dc31d06410c49c933715cd4d8e8dc8ee11a7a2f8475d91cb180e2f6c88f8e251caa44fc7468c79184239ac1d68c41187e36bc99693211b2248847938cf117923bd4436921d21ea10bc7b290591a0a387a6dad22524b22d2487a858a9c9b26147ee52b7a56e395475d8ea31a7a48948dc8ebb1caa44fc74692291cd6232c72e8b4924b22da487a858aa56f4adc75d8e551c9a32745f08db517c23aec8e58bc9180e308460f8483192a005478190350bb24d8c97989a91d6936d68e58bc91ab62f8475d91cb180e36d2825d0591c3d39367708e551d764adc5f091cb180e2f6c94b8ea318f22ea46208c3f182e361c9619163243a48946a1886d17920a3464a872d002a07c48008e4d196a37546e1904b20e6369c70a86bb0bbe3d2c63452b79e7a46e45f08bdb1d76447c7128e55227e3a349148ea32396308473588cb16020d043758cab229e397495990f51bfe41640358e1f256e34249ac4ebb9d7617b474d8e2517ca4cf455b8be31bee32149aa86a51bd949b62a08f9c9d77395488b8ebb1dc246e46208c3f1caa445c9368e8d26ae488490c8be117b64d548e48ded253a037490e8d431ab62f948908be3156239a46398e3b1d6e41644c8888720ea1cd46dc8c191cae34348dc8e5526a239ac88b926d24524d648858e5c9833306460a8d131aa6057c7ac5357a6aa472494e8ac126a239ac9ab8e551d76445a6cecd591b394d468dc8ee126aa472494e8ded1caa445c9368e8d245217fc5808c41187e2f845ed8dbb1cba442c8a4905726a248849198d911f020cc406e921ca46746e47708e550bfe445c9aa91c9253a310461f926d1d1a36ec9148e5d26a24884580910b2292415c6f68be117b648cc8dc8be522422f8c9aa929d156239a463991171682395488590391af248646208c3f24da3a349a892211a8a17fc580914920ae186c5ff8c17182a26a46ad90771d0617647a652339f020cc406e921c9f0346e46208c3f1caa445c9368e8d26aa472494e92291cba4d4491092191a8a395488b910b17fe3adc7358ebb20b22d9439490bf132246646748f1f9d063c7a9a8ce551cd636ac75d4e939a8a354474951c9a372395488b926d245247245a58e5ca3932f8c5f291c9206e1a9453251c9a3722a5c72a911724da48a472e91c926a2389490c8e8d22160dbc81c9259231a301495e535d988230fc9ae51c9a372364472a911724da48a472e8b4b22160dbc81cce6b1196162c81c8b691b754d465f2933d156e2f8c6fb86a51909378e6f1932ca4333ccc5f292191c564cf455b8be31bee32149aa86a51bd94b3e5b392cea4334d54232863b25394a7e13e907e96772cec952529da2422f945f18a6526c343946424e5b8efa4c0a9aad1b91caa445c93692291cba4d545f28e5b1c4a4cf455b8be31bee4d846425355a22e39542ff935520ae2f9472d8e25267a2adc5f18df718e609846038c8517c22f6c5e483411032186c78880151baa322c06e915aa6ab46e45f28e5b1c4a4cf455b8be31bee31cc64293551b02395488b926d1d1a2f845ed929d253e4b4c5e4921923fa4d4294ed1b9187e310472a911724da3a3494e8b01229236ea81ccb411cd6232c72a858b16ca3aea94ece552216445a94fc619187e310494f8e6b13962f845ed8cbb253a28ac8be534d8d4e4502885c13f1d75396e72a91171d7646e472a8e9b0bda38ec72d910b1cae445c93692291cba39ac70ecd0d16ca230460dc13f217d396e8dc8e55222e49b49148e5d1d3617b471d8e8d1cd6232c2ff8b01188230fc6bc86eb0682319c82b929f1d7604fc8a48dff1b7601ac9ac8d9f1a12366a885d1b91caa445c93692291cba4d547468e6b0bfe310461f8be517c6442c72d91b92216395488b926d245239749aa8d811d1a39ac1d688cb0bfe310461f8c1b182a2f945f1929f1c3a46e472a911724da48a472e8c3f18823a3494f910b1d3617b471d8e3526aa360460c8c1502be25946a98e430a764d347438f631a4e3aec8dc8be31caa2f9481b8a651baa30fc620911724da3a3494f8b5b16ca40e48e48c07132237ea9a6ce6b119603dc72a85ff1836305c60a80db050e4d3463b8c391c32073c09f8dff0c12362c6b982551f02319a70ed2211c3a40dc06d934d18ee30e430c925f1c32366c48b92331b3d396e82b874d2442396c152901914ca36ac75d4e5b9cd639542ff8c1b182a4d3463b8c391c32073c8a6535d8dfe4d726d5c729229938768dc8e55222e49b49148e5d1cd6299470e87292299387672a8ebb222d442e8dc8bc91caa445c93692291cba3a6c2f68e3b1c6a4d546c08e8d1cd6232c4e580f70bfe310461f8c1b182e2f945f18d71011238645b2914d027e488485f874d02be259468490571c86366c94f853b1b3e37fc30481091b1601ac6b98ecb18ce442c7c09037050d4d7e6a19072a6ab395488b8ebb2372395488b926d245239749aa85ff26be35e41a086eb20ae46e461f8c411d1a4a7c73588cb1c3a3e34580813f229237fc6dd93591a1a34247398d9b00d6367a9afce55222e3adc82c8bc926be36ac5f28be31cb646e472a911724da) (ReplayFast.packedGroup 6 0x3a349208c21183e31547488e18a6c736ec9938e4d9d3e378e630935d8ea22d049385259a56e38947868e8d248231e493292fb1842307c62a8e911c31315668293589d5331e495b8e2524ca3a8c7868e8d24820eb44658af925f614ec78493131bfe36ec5cd925f1e423aa2715cc7923962bb4579905d1bd62f1c6298c07181e304471586eb01723ddc3968a9f1b9237447be8f7f237e315462e4e2ba39638ac95b8e2518f249947518c611b6b32cc20292b71c4a3c3463c92651d3617b410b8f8d1d1a49046108c1f256644ec3a68e291c3a3a4470c52b396d232cc20292b71c4a3c3463c92651d463a6c2f682171f1a3a7c1058e511c423a349208c21183e4aa48db91d49c574adc7128c7924ca3a8c74d85ed042e3e3465984051b764c9c74f8c610ea22d04938cc79256e38949328f0d1d1a49044658c21183e207c97291d4a64f1bac993526595e62bb493292712591498e8898e9b18de498a917d1cb17aa4a5c5d78ddd175248ba8d4c1a30b15327e27f8f551e9e137c24e8fa6a45f026c4ac922ea54b472c5ea9297175e37745d4851d04ca48be82f90e4a10b472c5ea929718f241948b38f8b210a3f9a8d0d1cb17aa4a5c63c906522ce3e2c21391de9c7348247518e511c42460c9784be18662425c5f78c6898a7314c5d78ba917c2314c8e58bd5175e37745d4863b21ca417c5758aed08ca13a47c34be19e66419495b8e6b1f1648148ef4df1a3962f5494b8c7920ca459c7c58df0a27b472c5ea929718f2418464b8df18efa477a629cc5324123a8c7288e21203e232c6f88d791842307c1a08c61227644f49548be118a648247518e511c4237c4630834122764aa489e86eb203e232c6bc8cb3080a39f46108c1f16d2162c5a28e491d3617b410b91b71d2238625f0cdbb16822f842c54c5398a638e275dcc7920ca3aec7f34df19be2314c71c52c9a0ba37aa6f8cea318c244f475192091cfa37c463092c91c923a6c2f682171ca238848c18b491842307c8d08e911c3146867c68ea318c2407c4658cb3080a2d943fd858b11423a7c9789326a5933a8c9048e511c42460c5a4901f1196291c0b78c21183e33cc84492c91e722c046418b670ff6162c5088dbb1d2207e470c8d091f914b266108c1f25912c065a4901f148e460c84488cb1b3e2c2c5d08b011b75310e5688acd1f753dd65d78bad03e232547ba8bc70d1a3e626f8cdf11ab639f463c8c43180646846ad922f1c4a4a9493d846509d2327c6378f3b1f1a085c2f68e9aa3432ebc5d48ea51d36389483292b71cd63e2c7c44c439c923ccc83292b71cd646346048cab03e23c0c62191bb1fcd37c672e8c61227e3a8c912925b1c4a302471c8d5b245d310e6e18c091a7e310a629d27b08ca13a464f8c5318de389479d8f8d042e17b474d52a597923a8c9048e511c42407c465816f168a356c64a81f1227a370c9908f27254a36ec5b487971e2e129c6c88b9720fa14cc6cf522f98f2419495b8e6b245e3f9c69f8cab03e23c0c6e18c439b9e369c8fc911f18862f1c6888c49215d32ae64a8f75178e32aa8cbcb391ba532ae346911ea27b308460f913d027e475471c4d29a52e2f6c63c52fb9842307c97d4c53a56e39ac11d52279caa2d5c9138c529cff395473f8c53235634a473351639caa314a770cee122c54b0e77092c2a103395484051579dc2455a79eccab1e794bfe72a92fe9d5b395473f8ead0bfe2ce47288e67232e37c40e791a11a1242fc09f8c60a3a739548e9521d9dc24872720ce550d5e39048d490569fd339546f84e5d9cba46e2877d0ef2371325e64b8fe89f0f325c7c34f959caa3e52806ce5520194176770905c9e673ccc7154f979caa3e5a621ce5518853e9672a8fa49f5339547d44fa79caa3e9a809ce5520253f8e72a8fe29f3339547cc505f992e417a7edce551fb53db672a8e7ea0c3325c8304e8d9d1a46e2637ce5518dd32ce72a8cb29cd731e45758af121e54ade63c8aed15e643ca89ed13d08a631825edc26505d643ca978cb6925e1305672a8cb3080a36ec99393132293207c74f4be19d222d9470c4c3fa372399c72e4c41a372397490f8e32a26f48a489b4b0196d21fea60bcb7b16fe4442914d29718f2026c08890f29d774a5c63c89e311d243ca77bcae315ca3efa9a5cc79252e061404d8111231a4d2a71ccf3318f236b473e8e491c5638e477b911e994346e46048bc90d1a066c7bb8e5d03e24b7c6e18ca0a6333b8494b931918f139568dc8e551d7644fc9148e5d23723aec72a8c171b7644fc7468b01188230fc5f090f522912f865f08ebb239639547518c171792300c6dd8c1518b249441528dbf1ab6325260bd1b9182e395475d913f24521e5c72e4c17a372395475d913f2452305c72e528b95364a2a60bd1b91e663cf475d8c21183e395460b8cab17c22f6c88f92b71c56389489f8e8d1d4639ac4658b01168a2da47b692b30b15305e8dc8f331e7a2f845ed8ebb223e4adc7158e55227e3a3475191cb1842307c73588cb188230fc60b8c151b6a46e475d8e55227e48a472e91b91e663cf45f08bdb1d76447c95b8e2b1686395489f8e8d1842307c73588cb16d23db492c858a9b6b48946048db5168a2da47b683410b1636449ae8f831bc648826dad1b91caa3aec89f92291cb94ade8dc8e551d7644fc74692291d462f848e58e6b1196)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d747288e21232e364495492dd227638cc19892fea32f314c6a18bff179221b47b980151baa328c6c48a9f1ba24d747368b411ca2388480f88cb184230446068c1f232e10047488d9f1c32320c5b28d091f92162c6c192aea32f37fc3fd8d79232d2c6658c8edd26ba39b43468c5317fe407c7288c211822303460f83411bb647bc6e98da3153e2ce46e88c771b063f246848e911c312c6689d91f1226e34f46e78e25001a3a6c78185ed1eee085c6bc92a6a26f44dc63c51f198f24a5c9a58fe720c2419413291f09dbb4d7473693270d1a2d046298bff1ca2388463c9301203e232c6598405182230346c892a923064b7489d8e330682376c8f78d451ba61cb40f88b392312370c8ce8eed042e3e3496b8e9f0ea23b729aecb4118a62ffc7288e21203e291c72f8e7d1c3649f46378e251e763e3410b85ed26ba48948c191a11d762f2458c8c5324fa38949ae922523423aec4368bc91a523944710918317fe316472a8b0898b3344462c8c4f0b1e470258cd11f0d1a4094146918f1c054d7693e8e251cd649ec715935d18a634f493e8e2520ca2ffc63c8bc91632314c69e8e5f18de3cec7c682170bda49f471290651cda2ffc7288e21203e0eb473e8e1b18f22ea48108fe724524acc62c8bc918a62ffc6088c0d1e0640ec8a18cad229e4a8c90d52b3801a4acc99092bd1dd238cc7018d911b3e28547614b19a23e1a3458c8dcf001a3c0c7418f7723de4c343758fe7229e48a490d535da48e477a761c42f144a3c2296cd01f148e460c726ccf721114ace629921f25794bee8e591a1210a32049124d77a3061fea932cbd5178e472a95bce3923194b5e6108c1f25ad3bce62991a11d76301c5e48ca310da3bca715ce2b1966101495b8e2518f249947518e9b0bda085c7c68d771d3e4bec95992a52276053c7268c0f1822184c7be8c61256e38947868c7924ca3a8c3ca8dd125f64acc952913b15da38ac5ea905f23be2d1c7268e511c42304460691831c720dbc96c8c7716ce12746d152b39966101495b8e251e1a31e49328ea31d3617b410b8f8d1aee3a7c7268aed1c562f5482f92fb23be39446298c0f1822463469e8c6125661bbc89d86130336053c96f8ec320f14ace95b8e25231a2bb463c8e2b17aa4a5c82f92fb23be4adc71292651d4631847868e8d24821c5c8308d5b18a634f46028cb3080a3a6c2f682171f1a35dc74f8e4d1ca238844658c0f1822184c640800d1d063c548398f7f1efa36246c5814f256637fa6bbcaed1c562f5482f92fb23be0c2495b8e2518f249947518c611aee4d746dd52b3a55244ea6bbcc79256e38949328ea31aee31826ecccd11bb135de95b8e251e1a31e49328ea31aee2bb47158bd520be4bec8ef8e511c422bcc94b8c21183e2d2c9598b691c724b64938806b13621c5c7488d9f14aa386464184e3039e342486b4e4d9af22bb47158bd520be4bec8ef92b71c4a3c3463c92651d463a6c2f682171f1a39447108cb3080a308460f8c61169639346598405256e38947868c7924ca3a8c74d85ed042e314c5768e2b17aa417c97d91df1d1a49046308b4b055a41846a18d5b1f1a39447108af3252e17e471c92f1255244ec52a9349204e38a470e8fc09c9b36ec9ae8e9f10fe44ec95492d916ca3a4470c52fb98f24adc712926525f63a8c1a0913b1c9a318437592b2a5f74bec6298c071c5634646078c111b6a28045e48f770e5a2a7c00a81f11b9237448198f7d1efe053c50f83271fc6352c61d8da117fa3dec14890249b6b4adc7128c7924ca3a8c97d8c611c9a31e495b8e2524ca3a8c7288f0d1b6a49647194e4da56e389463c92651d463a6c2f682171f1a32cc2028dbb264e393297dcc53180e38ac5ea92b71c4a3c3463c92651d463a6c2f682171f1a3cec746924101ee2bb46598405181e304497d90611a8621b45e48c950e5a00546e48cb51baa3d24634935f1a260d3c5f78bed1b1238a482d8f7d03563a7c12a8c151bc636ea60ac9bd0416182297dcc79256e38949328ea318c23c3472892fb1b22305490f92df1c6644ec2178ea8982b364495b8e251e1a31e49328ea31d3617b410b8f8d1ca23a949a58b4922764bc498a8c151c654bee95b8e2518f249946298c071c564bec5e48c53180e38ac0068f030d1a3dda97dd2bd26964bfc89d4e2b98f24adc71292651d46318495b8e2518f249948e58aed15e641746f58bc71c56314c60392fb15a62b3c715936323962bb463c8af320ba37ac5e38c53180e4adc7128f0d24ca3a8c7288e211b224aa48c1913b25964632567d2f11692463469e80b91eee2a7c0f88dd11b8646fc7748c5c95a732cc20292b71c4a3c3463c92651d463a6c2f6821725f61e5c5b48f8d1ca238847469241090a2b4c5668c21183e3a7c567806b1d22367c70c8c83039e46dc5c78520959f2bb463c8af320ba37ac95b8e2524ca472c5e393631c564bec959913b0fe632cc2028f0d1d3617b410b8f8d1d3e1e5c6298c071d1a49043ed8ad3159e49c46cb8b491b0a463476792bf1b6d4bee6598405256e389463c92651d3617b410b91cb1f1a36ec9938b411d3e1d449384e2ba3964adc7128c7924ca3a8c74d85ed042e35e41a086eb18c244ec95992a71b754d8e8e592b71c4a31e49328ea31d3617b410b8f8d196610149b18c79256e38949328ea31e1a39447158e3325f6) (ReplayFast.packedGroup 6 0x388480f92dd19fa4a247288e2125ba462c5ea935d1b76407c641930720be477c5a58e5ea513367c1d688cb1842307c7488e19122e34149448f46a31744049ae8dbb16d2314c5ff8e511c42407c6088c0d17921a341a08ed723de368c3968a9f1e06388c8c48dd10bb201c48c5910126ba314c5ff8ed70d1a47bc396918909be3c0c0388f9b03e2370c95085d9002a375471190011ca2368c1a08bd51b762da4710901f11960b445d48d45262a4bfc7c1804b10ee360c841828d236a27ac6c48d8b1efe2d246bb4f7f9b0231e49808cb3080a4a5c8c68eed1c4a085c8b38f8d16063dfa8c5ce3325ba340c7e48d8323153dfe74e8e28a55344049ae8dbb18a62ffc63c8fe720ca3894954868d1dae47bc39681f12312370c950913aa55331e45ea906115d6325c715924723bd44ee8c68b49256d397e9ae92f11b7544069ae8dbb18a62ffc7288e212202397c89d92a91efe389474d85ed042e47c49ae8dbb2202397c89d8e511c424aa47bf8e2518a62ffc63c9297175e2eb46a18f9726ba36ec8808e5f2276394471092a91efe389474d85ed042e356c7c68f7f1c4a18645b4901f1196272c6598405252e303c5d78c111bba2ea478a8c5317fe372c8c68b4925ae162a78ad2a5231a32040068a971e2a32d496b858b1bfe3c845a58d8b1d3e43943098c6320be36145f78b07265d3e5e8e58f971f323f6c7708bc910da37546e18a9f231a3dcc77f8a711e1d47c68f88d3d2586066c787800d1e062c047c68c5317fe32cc2028bc90d1a3ddc37592d71e423a7a580d22f22794b0e94b8c79258648727bfc61918a62ffc63c9301203e232c6598405181e304488f8df1226e34a45e4868d10da3dcc6e5872d1dda372410b92d71f1a37fc7908d8b1d3e1bac7bf4e5fa2024d746dd8b6918a62ffc7288e211cbe4a5c73e8e1b18f249f46378e251e76447c8b38f8d160e085c2f68b0118a62ffc69e910124fa389488f819b1e1e00347818d5b2646314c5ff927d1c4a39ac93d8e2b1b96491c8ef5323a33e4212580d2252306468475d8bc90d1a350c4368f731e022a7c00a828d1b7237547019345194633ac8e98d89160230f491a5345a6ba36ec728901f1cea344c7199345260e368a8cfcbc9233d372e0cd8bc90d1a4952880d35d1b7631e4980910117aa472c9ae8dbb1ca2388472f8cb3080a3e3479d8c6f22764aa46e586eb1d3e4b5c7904dcb8c32397c7c68f3b18de2f548e5926518a62ffc80f88cb196610146078c1125ae37fc6c58f211d3e02e46e59142a203085c2f68e9b1c4a46f489d8d5b252e31e457e8e9b1c4a43cc5888bd523964d746dd8e511c42407c5238c531cfa386c8f692251692460c75d9089220233ac99151c5a4ca314c4ee8d151ec241c426791c518b947b65ea91cb24ca35246298bff1a3234f48f6800d1b863c0c7418f751ee641dc4ad879f208947b66298d3d17aa472c6a48bff23da4af28decbd5239635246298bff226e34a46a1886d1a223bb477391bd257a36647874f218c32407c4658dff16d2308460f8e9100d638647908d0926994d766298bff1ca2388480f88cb1a3232cc2028c11168239b49ae8b191a922f5493291cb1fae2c645ea91cb24ca39b46298bff18f24c0480f8a47182230349608b1917aa472c9328d4926ba39b45a08c5317fe407c4658d19196610146088c0d264e0d043f98e9f195a1d4415287b51c0e36fc7b08f771a4e163c1bb8ae717fa362459c881f094d4b067c68217068217b46568e9b054a38947038dbf25824c349588eec9faf44ec9548fd7042e3e349938e9f0ea21a3c7898115254e368c59c84231ba60ddc92b4fd797aa472c63c930118a62ea42f68e9b1c4a44dc69490211dd92c6658c91cb26ba39b47288e21203e232c65984051fae2c648e5935d1cda2d047288e21203e232c5238ea5230646848c78e251d363c9c2f682171f1a49447288e2123064d745a0901f1196308460f8cf725b22c2c0d78c8316ce4b6a928ce33262a4b5c9288e51262a0d9c5a0901f119632cc2028c8309be04cc5b387fb0b16362c3a88d791db23a7c4bd91d0a4a3367c5bc84011b4637fc61d849d1a9e35e498892509d4b3944736935d16323a948e58c5317fe30446068d3d03364b7c78792f70e4a2a5c15284ff032a32d4957924f09be2fbc7d38c3b093a31dc86389011a623d4a957cc5317fe34f48e5819b1e1e0034741819509fe1c946108c1f1ab64abc87c90ff20e62fec2c78eb51dba137c9088fa6a55f314c5ff8d3d2396066c7878a97205e00347418725181634646108ba9183e356c87c90ff20e6163c30f8eb5208a30ec7f184df255d3a968c68ea51c4a47a47358e2b248d3f5e89d8df1254a48bc9548e25227a3a6c8c68c810bda0034392821720763c546dc8fd71f1a4b5c8488e751a2638cc9a293131fc635e434791d11d3d424689d8b411842307c8488d7923a942466088c0d18ee424461e8d9f080214ec6ff52dba5b61fea927cc5317fe34f40cd8f0f001a3a0c6108c1f212e0cc475a907315ce08042c7924e9dbb314c69e8f0f152e40bc5d492afa49e425c43b908296334d746298bff18f2394494b8baf175a2c6488f8f971f323f6c7128dd51b862a7c5e4930d243a4b0c98c913b232f463496f92bc9b8b2d046bc82431b8947562c58b6523a92c66346935d18a62ffc5e48b190d1a)) (q (ReplayFast.packedGroup 6 0x3b9c97752a189be314c95084311b8624e47aa804b1f052c3e8808341252e31e46d68f0d1c4a39645878b11223e49949048b8318de3cec7c682170bda44fc80f86bf16e6314c73e8e1b23763bec6b3828d255546ee63c8f0d1c4a39ac8328e2b23763f9a955cc6d1c0549ee95e90fd9dd243f2607c52908624622880d101181e32746298c211822303460f8bff24f64aac43693170e5a2a7c00a8f031ba232d46ea90350bb2375c9af8eb5237e48745f051bfa20249ec6078c9d2556314c5ff886d262e1cb48df8baf175a403290ec2f523114aae8808ea3237e4aac7158c79243a44047518c0f193a49ec6298bff237e4aac7158c791dae1a348f7872d03e246246e192a1244a3aec71292532376418290ed1bb243949ee8808ea324f6477c8df92ab1c56491a961cc5317fe34f40cd8f0ea55731e45758af11cd637ac82e92ab1c49303e607910118424b0c5b290591c3d4b0e8808ea325864a94912922f227a472c64087251b723a346f88e252482232c94b927b23be0d945a58c210b16490c82c8e751c3e38748e952c3a37e44047518e2b18f24b0c9a58dbb237e44047518e8d1966101471a90f518ba18645b48b491a52202c2c58e251196490262ed225230e447c88c8e2518de3cec7c682170bda3a6a961d1372586389492992ab237641829a5d1bf22023a8c9a591bf22023a8c63c8c5d1d1a49046298c0722023a8c436914f22023a8c29d90f51d1a49044658c53180e46fc5d78bad0ea237fc6c892ad244a4af4944923ea29f453c37590e920e23a8c629886d1792301c6108c1f192a2a7c00a8db9206a3ad473a91d31c3a416470f5071802a37549af4c5da586494c95590611c5646ea9a5ce25223e44dc6949225230f4a24629523f9b863e62607d10121e9304e5ea91cb18a62ea489b8d29204248928dfd1011d4630848df8f3d1826314c5ea91cb180e49946078c111af21864347923f229d304e87a91011d46304c8e98c21237e3cf45ea91cb1d1a314c8c391011d4630848df8f3d17aa472c62988cb2696108c62e90711d4638ac9148e2523d646ea838d07110da412c7738b69244a2d24405858aa697232c8808ea3184246fc79e8bd518f24d2c8598d11226e38948f5927920ba3f9c71591baa697314c5ea91cb180e499468c929718f24d2c9128b4905d6202c82e858b1fce2ce45b48d1110da473c6dd83772381461e29f92411c4a44dc6948d1110da48948598d83084631746cd8ee707a62d9c6858fef13ca412e5ea91cb1d46314c6108ba91b762d0481092251016162c5b2904aa0e32f5463c91371fce389493c905ca5d34ba485b50b398a634f45ea91cb180e49946a48d19175e42cc85890711b86317495e8f0f188a09f48c34c13984244048df8f3d24ca3a8c7468c13181a277468a91c51ec248942678d29101638b47b18e251b0233a46a9924124c60eb467b8f64a37f356c6418bd523960d043f98c53180e49948808ea31d1a30846088c0d192a2a7c00a81f11ba23ffc8618dd51b8632b48df91d31a4e41cc62e8d891dd2489475d8e2524824a2c82c8e1e99071fcc6298bd52396301c9328d11190544066298bff2202462c9ae8bd524ca1fcc6888c8323954d768c5910126ba36ec5b48c531ca2388480f88cb24fa3894832911f1f16460c96f8c8125122a5c75391df196a2d2c0d18c9f066238cc96e8a150b15460e93e8e2518a6462c6a1910126ba36ec5b48e511c42407c465918324fa38948328f8b18f2459c88f918b22024d746dd8c5317fe3944710901f25a20cc471992dd260e368c76b91df16964bc2968cc7924fa38948b3918b26ba36ec9808cb3080a4b4426793451c72407c6108c1f1c3a3a4470c4e399c523e3410b8eed169238e28c1d2251692460c8d083411de6362482d4c83a18621b454f9316a0b71e5c2c552d19ab636fc7038e2f252e31e493e8e2522ce2c1c58190651f16447c629918b1a8644049ae8dbb16d22ffc7288e212602407c46582d11966101483992d118d24c5c6c4834f2342477c7768b4b0346085c253858b1f1a2e5c79d8e291b3e416c64181ab1d3949f69ae8dbb24fa4adc93e918b2202314c5ff8e51175e2eb496f92f7257a13fc0ca800d0e4a2a5c7418fdb196a356c5f052b7a31a2d2495b4c9f89fe314c6a19097193e137c5f783e112b63e9c8498f5297c3314c6108c1f26be2f8475a528997fe21b46e5518ba202314c5ff8c791ca22ebc5d6918b251238948cb92891c4a3a6c2f682171f1a47b49ae8dbb203e32cc2028c21183e4b5c98c92891c4a47b49ae8dbb238a46345a492b6a63338a49458e911c31465e7cc921d1b864c648cb528998f241947f38e6b1c5646ea8f6d35d231636ec93e8e25223e3aec9128d5b23d9462e8c590851c4a49f48c590851c4a2f54880935d1b76314c5ff8e511c424a2471993152276394488092891c664c5462992a9231642147128e9b0bda085c7c68bd526ba36ec5ff8e21203e0b4465984051906137c6f48e29198a48dc2349183231a4bdc27f90971b023a7289dcd9f16f2368c61d849d1a9e42dc97b913a9bd3304c60685850e9a37a484b5289a6ba36ec880918b210a389474d85ed042e3e34954928917aa314c5ff8cb3080a4a5c6078baf182237745d48d79034624148728e9f20be184c0a789e31efa46340d08d3d03363a9c78752899ca2) (q (ReplayFast.packedGroup 6 0x441c0b78e671c12214467a90591d1a4cac72e51079c5605bc89b8e6721de458c2028e3520a623a44f18fb1220e2ada89fcaf1227d481e5b7816f1cce4164746902923f61a9c7e6518782de399c82c8e8d1c1221446799187265639728c3c16f1cce4164746918702de399c82c9207160e40a47e08e8d0a7e414c61e8d9b16d634247e58e651cb9461e74a8e5d02de399c82c90291f8233cc5a18e8d1c1202744288e6516ca134c8448ba10ff5481e903816f226e399c82c90ef156e33cc5a18e8d1c12214449d8ffd162242247328e5ca40f38ac88b816f1cce41648779163080a38d471d85ed1d3638946798b43263e3a349038e2b1b5a05bc733905920523f0472890ef22c6101471a8e3b0bda3a6c712906508ca29946798b431d1a414c49e8e0910a214fc8c38ae91cb246c42b78bdb1712392c76489e31fce447c9738eeb2112341418d8b9d1e8d2f6e715816f1cce11945328dad20b243bc8b184051c6a38ec2f68e9b1c4a461c5748e5917be2f7468790291f824194746905312763a5475c8b6b1a122f6c58389e31f963f9c84b92e697b705bc7338cf320b23a34704885126563972903d05717b6481a88fc26d1a9e351c1989364a37b399c60e8e50a30f05bc7338cf320b23a34704885120ca459c87991871c5605bc733846514ca466c43d8cf3168641647468e0910a22c44474908918f24b9c6a383311ab644728c3d32b1cb944de7158e6721de458c2028e3521923ca28a5cbdf17ba452a89fd0f3156d416688b8b57235f4c7c8d78e509aeb30f474a8e8c95cb2d3c5aa8520a1a7489c8b9cb7d1702483a75bceb71fd245cc5ab8e332226458a7f4d117183a38647f48ca5263d3f3e77e8f2f098e349c84a52c995de2bd49644c879bda45541968223190d3d065988b291e81361e6c38fcea2071de48814edb9ade3b6a6f3cc0104fa379a99dcd872675385e1308c031c2d3e1e7638a651f0d42ae68281cf2155396e56b8e5aa1c72cf48714ca39a86301c6514c919d8e324294dcaf92535436e5bb90da99a7334c86950dd95ca4372867cae5219d43165e890c4978b2f146ba4d7b96a62dd46bd4c619d6e318482c4e519d6e394482c522598c217fa98fce510bfd4c36603930ca4e749cc6dd52459a964912925cd87249547065e391c0a41b0bac9064f01980e3c028cfcc03233d372e6008dcaa287300c8a1529186824a42942cd1125094c3e69c930ea57312f495c52559812495272ace55263d40966039024a6531a3c99452039682480a72dccc91cb543ae6048daea6073324981522d884e48b28cccbff233145065b391409bbf301c6ef518f967a463a740c4691d014af660292bca64330049904c7998f243aa87fcc0521fd31e663c8ab6a2a73ca48a94cbf9e5232fa8e3cf8b238e417a84bc2f50662137c2ec90969dcb3b947a85223a44636b260fcbcf17a231f28b4cd11084645a289acf6d226a3fa27bacf6d0bfe368c7284f3b8a7e43bc73c4c6f9d464bb474d8e489d472ba474d8e491da93ade75b91179c56445a786ccf70362365263ccfe715d62bc483091c797aa41728dacbff1a6e46d2715ce2b238e31e46308e5d1e1a3a8c6528e2518de4c0479d8f8d042e3dd460f9225227e44dc8c391bd223d44fe8e38c611d46307c9128f751e1a38948328e5d1cce0b446528c6f227e2ea47158bc918a6301c63c8c211822303479e92df257a00343928f03207632546eb886d1b463f9c8e28e2b1752471c6308ea3183e489489f8ca0a38b447c3f991c51e0e430c8e98ccd08d23a7260fcf751e1a38948e38c61175238ac6298c071842307c75d8d291a8621b479e8ef3262e320c3968015223e40d475a8015196a36fc1988c9f04da48727bad1c71cba32946308ea318de3cec7c6821718f24c047868e25175238ac5e48c53180e30846088c0d183e36ec7ba8f0d1c4a471c630913f1cba2ea46298e2b180e30846088c0d195a36ec7868e25238e31847518e2b226e304c8c3911e995b3cf465092df223e4af4656903b00193dd67768ebb1a52350c4368f3d1de64c5c77a8f7519062a7c00a8f030b1e39bc823911f196a17646ed8be0975338ac8e38c5317520d046308f0d1d4632747128d29226e48948c3911f1a2242cc2fc90211b7538ae7158e251e1b3c348e38c611cba3a8c92d4e2b9c5641947358f8b248e477a8e3cd5b18a6471c5ff9101241236ec7868e25182230348e58cab2396314c5ff910124123c34712929718f2308460f8bd5233e459c54f801503e23c0c65a8dd5206a370c2ec92c3244a099475d8e531a86328c76b8be09957447c6098e53068232b46e08caa97c32f8475a82f51fc5472e6298bff220248247868e25239637c484291a125f6394c912800d152e0e746e18e83208632d46078b0ea38f356c629910124123c3471291c7234248946028df11ca642148e5913f22362dfc5bd92ef252e3c347128c7917aa459c5838b0318a6350c89f901f05a2482424e934923a626f473852ef9b36367c97a8431001a2a5c6e18e83208632d4587c93917c1471e8808f0d1c4a482462991c7220244fc80f82d11e1a3894904929718f22c3c5ea916716062c1c1a092ef16fe2dec89f911b18a6301c76b8d9b1b3e137c7868e25241216149508eef244a089c75d52efa3a626f473851c7a38e44dc694886d244a461c88f8d112166) (ReplayFast.packedGroup 6 0x38ac74d8b7f16f22e2461c8da31c66353c7e89315216e393c53c90170276323c7248ea31bca380c8318bdf17ba3a2c7f290191f1a0cc49878e291a3e44a2860ce19218236246d18fd11c652b4671588cb170236ec5688dbb16662b74477811522fa389474d8deb0bd92b465688b690ff63eec6218d8921aa3ebc5588ab51ac22994039917d1f2238947998e6f236a3c9a568d117170236ec9128deb18c217b460e8e9b1c3238946ec917d15a243545588faea1c338ac66b8b79170236ec73391371e7639742028b691c6a38ec2f68e9b1c4a3edc89f8afb1f623ebc2fd90e1022a23bc811532b9c923a8c8318bdf17ba36b48f35187a1e632fc6448e59217b2f7c5ee91e69f6b39249764deb9c562e049128f6d080a38d471d517d94ca43cc8a58cbf22f93ede6dd8b6919b22b7c7db90cd0cde37ac7da4fb79b762b7c5b48cd919ae408c8168fb70bf637ae0fc8114a0a733fc0b7816b1c12399c42890591d1a44dc8298deb1b7642f48c38e5d169239945b4932b2116335c25d8def15be38328c3c16f1cce461c6c48e5d1c1205bc89b8deb217a36ec73390591d1a0274814816b19fe2d247328b690b1623bc88351879bd636ec8c38adf02de399c72e8e0902de44dc6f590bd1b76399c82c902902d633fc5a48b69220f3f046688deea30f445c715816f0a7e399c82c8e8d230e43bc8b184051c6a38ec2f68e9b20a62e247649107263e447482b8fd11dd633dc9738e0910a2383458890891692397288ec2eb04ca38327e8cdf51a9e30ec136849d1ede1cd4442856f1e863cbc19888771fca418c7249199236a3a826f5c16f1cce41647468deb1cca39726f5d1171c5605bc29f8e6720b23a348298e0910a23c347758129167a2e2476490ef22c6101471a8e3b0bda3a6c8c3931f013a36548c7908b19ce33d46f58e2b222e2cf482981291c1221448458d9519ea339c0b78e6720b23a345c48ec90a7e3c347758d4f21de458c2028e351c7617b474d9187263e02748148ae915fe0bac58984a320ae09b472e84011fa2363488e8d890ff62d947e04deb9c1a0994213905704da37ac6c48e5d08021fec5b28e1914f239247519063230a36b419892ff1bd937ae715911702de399c82c8e8d20a62e24764931f1c1a099482b826d084e2bac6a790ef22c6101471a8e3b0bda3a6c7129065230e37ac5ef8bdd17663f9c8c28ded22aa386c7248c0718e6380c8c08dfb097a069c39a8e831baa3c04399801517f63cbc65e868b218d2ece7158bdd17be0cc47978733000e343c71785131ab631a26f5cafd1d46488c8ad8ded06623c7c651511d9c4a41947a18733000e3a0c7179367066244746f58c6f194637b288ece2b1a22466c5d9911ca6cf38948328fe71fca32346f6906326ce32fa829c16f1cce39740b78e6720b243bc49d8eb920a62e545c78b9d167a3a34704885102d633fc7e68e2b222e2e74704885102de399c82c90ef12763ae48298b8f231e2e548c38bdb22c6101471a8e3b0bda3a6c5fc8df5167a3a3474a8e2520ca4c7c04e8ae915fe23fc9098de10946415c9038e2b05ea360c71d85ed06623a046c4858b1af239444c8933b18dd481e7f38fe5191a37b48318cbf178e385c7244fcd9c1a2c1c586908b2656335c65c4e819d0237b47e692ed197e2f1c3bc93389f9b3a6c70d8e491c06328c0998e830e663bf2740ce2b1d3638946d6916720c6386c7248e0302663bf43998007233638bc4aa911ca0a72e7459e816f1cce4164877893b1d723a34704885120a63a0470688ff1f7a39747328b671f952cbe56a8dec9d0305bc733905921de24ec75c8e8102de399c82c8e8d165e3f347328e5c9d0339740b78e6720b23a347048851205239945b38e8126553d067f38dec9f9b3824428816f1cce4164877893b1d722e7459e8fbd20523f345b38e5c9f7b336c5c59088965f05bc7339059160643bc5ce893b1d7240a467f86e506d20f7c8678b2f1a123f02597d029165e05aa5fccb9d167a05bc733905921de24ec75c8e8d1c12214429f902902d633fc9738eeb231e33dc6818bf9219e42245888e0d16062c1c597cce5165e3f32706ce2b02de399c8779163080a38d471d85ed1d36389489b893b227e3ff25cec16f1cce4164877893b1d723a3429f90291b762dbc5ce92e71dd633dc6818e0d0ffa3ef429690c11f813ef60b78e6720b2414c49e90291eca20b47e04b9d9c5605bc733918717b641648779163080a38d471d85ed1d3637d449d8eb91b762dbc71291371d1a40a46b78b9d1b5a418c7248e5d1cca3ef456f809f227e3d025cece2b02de399c82c90ef12763ae46dd8b6f22c6101471a8e3b0bda3a6c89b8e8d205235bc55b8b9d013e39747328f40973b05bc733918717b637d45ce8fbd1cb93d067a08e8199b63f327ded1171f7a3e340b78e6720b243bc49d8eb91b762dbc7049137217a3a3474a931f22c61014814816b19fe2d247328def1d0233846688e29240e386482b8a7905ea4d025cec16f1cce4164877893b1d7236ec5b78e09226e42f48c3816b19fe392472e8b491bde333c81eca65229632fc8ae4df59a8e35147f28e4920c53ef6715816f1cce4164877893b1d7236ec5b78e09226e42f45ed8e8d1d2a461c67f8abb1bf23a2c9808b2b24de4ccc8aa8bff199e2b746398fbd0c362d1c6fa8ded0e6a40f499f8fda97b7)))) (q (q (ReplayFast.packedGroup 6 0x3e7a68ecd1d0ff540be7338bf91cb93c1e73390591d1a19dc3018ec89f13399c806c9911ca137f63928dfd19532f345e88fdea3f338ac7338ca11842386c6009029080a38d46dd90591c7617b4746853f23f2328469f91c5152e0e7465a8ca9177e40345e68bcf1ab631ea654ca97196a34fc6548bcd179e356c63d51f9a3f24c846d38ec91d2a380c6c88c3f0c0610045a08eeb144a33c479e8e3d26172d9468287fb1a3a3d1a697cbc518ed3476827809c995338ac88b800d207e1c947338ca11842386c69f8c01181640a42028e351d023e346dd90591c7617b474d931f1d1a343c5e18bc11952394470c8d1d1a5e347c6898fdd261638a459c8c3b1c0634347648e5d0a66071c300898122a2303459d816b1182432a68ece2b1cce40a42028e35180200346878bc31ca22f0481f8e3b0bda3a6c68e8533038e18044c091511c5640a42028e351c7617b474d8e25225241947c591371f1134767158e67181630040068d0f178639445e08725194234fc82c8e8d1d9230ec7ee8d1d26162a5c65a8f07152e40bc65a91d321f642a28e9cd5b18f53c1e6ad8f48a6172a5c79a800d207e300413e86f326163a22650ce2b23621c9464051c59c5640a42028e351c7617b474d91c522a22f5c712912920ca3e2c89b8f88a25f2f5469f8d11264244ba8e2ce2b2052101471a9207197e3ee45ec8bd71c1e0eac8e28e67130239428e2cd5b21fd419e61c8d5920cd3cf648b8e3c981b134c71e4c119c5640a42028e351c7617b474d8e2520ca456c7f390bca20f38ac81484051c6a38ec2f68e9b1c4a41947c59137124a441a76dcb651db53f367158fcc9843418c8ae8c539b5a32fa934c427230d40667158b9d2052101471a8e3b0bda3a6c7128ded15a2316c5ec9018a40f38ac81484051c6a38ec2f68e9b1c4a44a49039269160a48f2998c5a71d912c167159029080a38d471d85ed1d3638948328f8b226e170c3528c909753399c82c8e8d1cca397291ece2b2052101471a8e3b0bda3a6c71290651f1637b45688c5b17b72f7c9a0d0e518e549a67159117240e40a42028e351b76399c82c8e3b0bda3a6c98f8e8d0a7e39747328bf924d2415c1a093411cce39745fc90591d1a39946af8dbb167a33fc19f905517b648f45b387fb062a38f46688d0917262cd43948f70a47b36ec73390591cba2cf47468e6517f20cfc82a816521de3ae420087fb16ca38f29a0d3411c7a2d9c91e8e6720b23a347328dbb167a33fc6688d091ca22ea45838b051fde3f2c59a89e526612ea67158dbb231e40a42028e3517922cf471d85ed1d3638948c392ed11fe386c8448e0319ce33cc6ad86f31dea45429a0cd9b1aea30ec24e8d951e1a339c6798eeb22a2394413689911ede1cd48cc4cb99b762cf467f8b07160a3fbc6708cb91f792f6e7338e5d1b762cf482c8e8d1cca2fe419f905502ca43bc5ed8eb908021fec5b28e3c97b70cfc82a84fd1cce41647468e651b762cf467f8b670ff60c5471e8cd11a122cd45868feea47b38ac73390591d1a39946dd8b3d19fe40a42028e351c7617b474d8e250a7e4234909908b19b6335c8c38139035e04a46ba8d9b16ce1fec4f28fef161a37ba934ce2b17f2399c82c8e8d1cca2cf481484051c6a38ec2f68e9b1c4a43bc29d8de10cde27942fd905520560c049349205230e0994070923ca4d338ac8158e6720b23a347328b3d2052101471a8e3b0bda3a6c71290ef241a461c638826519b633648458e7702522ccc934520585d6484a99dcd051c793a067158abb1bf248048f352079cce39747159029080a38d471d85ed1d3638945ec8c7317ae41947c592071c562fe473390591d1a399481484051d7e2f2c7c68bd917ae40dc00a8dbb167a3a0419f933b1c56445c81484051c6a399c75f8f8d1c7617b474d8e2515fa461c5ec8c7317ae36ec8328f8b263e44dc0b28ff51fee3b1490290e506821bac5ed9056a67741546f0881f22863a7a740ce2b2052101471a8bcb1b7638ec2f68e9b1c4a2bf48c388ff17b22f5c7ec8735206e005459e9065211238c46798ab5261a4542903d20521c937862c58b651c792fe609f8e3c97b74ca474f52059c5640a42028e351c7617b474d8e2517ae44a48328f8b226e48127e6cbd917ae40625cece2b17be2f7480c4cbda31e380a5d9ccc704ca485a89ad11d226946be8d79116a23b445c65291ae9c7b445c73391bd263e38625c1ce2b17062d5c74d91351c79441e5148c90a053399c87791629c1b00347818bb0a047418c6d68fe5108637b26b0d0cd1bdd454672490631b5a4cac65f92ec98f341947f38fe518f2452c8a84ab5991a43567f38cbea2532bac57891869d4738ac7518bdf17ba343a751ce2b1e66464c63791631c7b38f42f64e4f8e2a416474650c19c563be28ebd1d7222d3ede7158e3a95a3488c6f650e19d2232947b64fed9cba48946528f6c98b72f745eb8e279c4e488a79dce2b1d164c0499952fd96fe2e247648e8c9743422c7158ba109762de46dd8cff25fa291c19f84fd1cce44dc79d90551cba10145b481151c6a07e44778e3b18b617b46678cdf1d363fb4712917ca5fb445c5d085a1097635b45bf8b7917122e046dd8cff25fa392c66d8cd719b233d467b90e115a22bb490b8adf1f6e4a047d98e5d1b061ff44f38fbb244a43647b69057080a37ac2f68e9b2182) (q (ReplayFast.packedGroup 6 0x340c9038a65067e38f45b58ac1172533966728f47144a433a8fcd1071cce416474691f91d060e4c43d8e070756481c30d843f176e25542898c6922ea402c8078d311a2620a479b84df007a04ac7648c3b216d2ede7118ed10a7e399c82c8e8d1dd633dc973910717fe481c30d8dbb167a33fc21f8aff14ca333c558913721de38f47288d05176e059419f84fd10a23ff48278adb198e3d1c67290cf144a3a5475c81c716d6180458f8b34976f38ac29f8e6720b23a347758cf725ce36ec59e8aff240e40a42028e351c7617b48c78f0d211a3a548c28e1b1c060fb45db51f997fe481c30d8d5b20ed2ede5048f66a68f38f473391c5220e39746dd905919fe2cf4903861b17fe4a547c48d451bf60eac6ea80151d1a39949a38bb71aea10040948d4b1c4647e468c8aff14ca2d943fd8ff5163e32e47ce4bb79c56388c903843f15fe29946dd8e6720b240a42028e8d0a7e3b246cd807116ce18045fa8b1f1fea37843fd8d790ea239442d39011176e03147888e9f1f1a440a7facccf156244dc877866f13ca3ff456d8deea68f399c82c8e8d268e36ec37c91c5220e4a546a292071f122ffc6fd83ab1c46399c72e91f920b2375468c8d4b1aea3e740948cb8a68f3b240e38e509973399c8e28e5d252a2f249038a6515622c1471591072052101471a8e3b0bda3a6c7128ded22ce38ac88b920714ca399c82c8e8d1cca3e245ff8d451bf63a0c43d8dbb167a40a42028e351c7617b474d8e2520ca4c7c65c8e2b222e29945588e672052101471a8e3b0bda3a6c7129065263e09944f1905723024d1c7f34cb9a1160cfc82a8de11ab6037429d8fe720ae4d1e2899346a3f3399c82c8e8d1cca2ffc903861b1b762cf467f843f15fe29946678ab1226e43bc29f8b3917ee47e43008d8b0ff619bc4f285fb1ffa40ac56d8def0272422c65c8c3b1b3547e673390591d1a01c461d8ec8a20745b479552959cce2fe472e4ba9905a38f2883d1071cce2fe472e51079c56481c5329029080a38d471d85ed1d36441c6d6906308ca3922883ce2b240e29945589029080a38d471d85ed1d36441c7458f8d08ca392464790631752339c67a8ceb1fca380c5708b051bd92ea657f917b20c638ac9038a65198e2b6c6dd8b3d087e40a42028e351c7617b473390591d1a14fc6ad80dd0d4a3f946f68c0317923dcc95c872d002a36047688cb517524c3c70183df231e2144827929526763baa883cdbb167a414c903843f14ca2ac45d38de524de386c679910716763ce464390631fca38446ad8d6718062f242898d3906ce440c7b94ae186e20d9c2898c0317921de4881919ea2ef300c5e492b8a6774cec7b25295a22e40a42028e67263e0cc40af90571c5209941979294a61f0d9c90a8d1f261d440e881872d1a3e45da8e2ce2b240e2e945d38f951d0640a42028e351c7617b474d8e2514ca4714637861b17fe476406e915aa38b119453252079c5640a42028e35240e47145708e2b238a47e46089029080a38d471d85ed1d3638948948ff5222e3b7c733931f1b8a415c82c8e8d1f3e3b2429f8d9b205e47148fc8c111a7a3e247968eeb19fa29d40528f65209e43ec72e4ff5a20e4542570cef91f72386c8e9d0bd22b93b7e71591171cce4c7c6e290570a7e41647468f9f1b363b2481484051c6a3a047c68e3b0bda3a6c76f91511a7a39745b383d31e5a474c33789e515c238ac88b902f0a7e399c82c8e8d1f3e366c98f8dc520ae40a42028e351d0238ec2f68e9b1cba43ec89b8ff51d8a3fdc1e98b67238a47e46088f8d1c4a44a46dd8fef1b0603848c39167265247dc74f8bc90dd641b470c8e2b2052101471a8e3b0bda3a6c71290651f1644dc86f872902ae3242570cae11fdd474e88b853f1cce41647468f9f1b364c7c6e290571cba0f4c5b38dbb168240bc29d858a9e5b445c6008c0b1cce4c7c82c8e8d0a7e33a46818d091dd638647838c391bfa4672836cc39011235648368f2ca1f736ec5a090fb1c793b7e71591c523f2304481484051c6a38ec2f68e9b1c4a44a488350fb96d602741e9853b0b15371671591c523f2304481484051c6a38ec2f68e9b1c4a44a46e290fb1cce41647468f9f1d9214cc6008d3d1dbe003474191991ca137168839150a1f743ec6e28e2b1cce41647468f9f0a7e366c81791c523f2304481484051c6a38ec2f68e9b1c4a44a4827910722a23e247758cfd1a0610bc8e98f649b8b02747158e6720b23a347cf8ec90a6614fc6cd902f238a47e46088c012052101471a8e811f1a36ec71d85ed1d3638946e28e6720b23a347cf8ec9086214cc8fc8c011a3a2f241a0907d001a3c0c6ad8c949b8b454469e8f891dbe3bac00687251e0646c49118e5d23ee2d9c6e286ff1792162c8a19148a1f7399c6dd8b411cb9474e37f8e5c9f3f38ac8e291f9182240a42028e351c7617b474d8e2522523e7c88391509bfb346c6fe4d1d9c5647146089029080a38d471d85ed1d36389489490651f1644dc91e8843124a32427cfd02f238a47e46088e671f3e394488b8d3d1cce41646ba8dbb263e30748cc8e191cba2d042008b651cce4164746853f1f123bac67e8d050c4a10bc68e8f649f3f38ac69e8d192052101471a8c3b238a47e46088c01181636ec71d85ed1d36389439a8e832362003491191f717923f745e185411f2a41fc5e68bd1188a) (ReplayFast.packedGroup 6 0x3be47dc8c209aaf352c81484051c523c8c6ab88e315aa344c85b90b9032e34cc5e88cd300a23d4a69ccd39080a38a47918ad51a2601440cb8f5295ab355c47190c6967f34140e790caa677189499d4e2ba26e43bc0888e2aa4f739b49035347a052101471a8d411a8a445e77c8c8e9c57026c7fe50c99c56432299ace2b26693afe7158ebe9c27384c88b4fb99c563ee277cce2b1df14a3e715928ea40338ac90051e19c564782769ce2b1da52f9e7158be69e5738ac79551b19c5646c28d2ce2b2349466e715919aa06f38ac81b4e0f9c56383a82bd057222d38ee7158e3a9f4338ac7d04ee39c563b8a7f0ce2b1fc1308e7158c229f2338ac7c84e199c32445a687ce2b1a1d3f667158fd89d1738ac7454f1b9c563c6a7adcd131b3a02244898f5a9843386c85e8c20a1ab435460851059876431a8e2cde51c3645ea903d207238a119453252759cce416493a8e8ca38b38ac8e291052052101471a8d3d240e299471d85ed1d36392469f906301ba3f92882ce2b220a00347418f03268e4714600920714ca40a42028e351c7617b474d8d5b1ff239248318dad0d4a467c6f651059c5644148e29347240e299481484051c6a38ec2f68e9b1c4a41946e7927b240e1a94532527b9bda03747f351059c5647149a392072052101471a8e3b0bda3a6c7698e491ab6481c53290631b5a47145588dcb160a37b29a3ce2b222e481c5328e6720b240a42028e351c7617b474d931f1d1a43bc29f93471d163e3488291c51802481c69e861b24f63a0c6ad9076a4f738ac88b9029080a38d48e2920714ca2e9c5d28dbb1cce416471d85ed1d363894832931f1d1a14fc0068f9515fa3a5c72a927b20ae2cfc90380dd14c92cfe8938fe71bda2cfc56a87f9210236447838e5d1dd61bbc79e8de123994206903800d1796186c8e28d3d1a3230046058dbb233a41fc2a090811ab641da882cc6f1c92323c5e590631daa36b4882905725ea38ac81484051c6a2f2c7c691c51802481c5328dbb1c7617b473390591d1a14fc66191f7022220649909207103247145e58c01001a3c0c6ad8f72a6434c847318e031a4e339c6a08563102e3bac0528e7b08a21e8c8268ff31d1e3fac4098e9f0dd63ddc54f8fff218638a46c184231a0e36946cd8d7b14ea2fa2731ce2b0222481c5328cc3238a30046dd9029080a38d471d85ed1cce4164746853f1b5e3c3c7748e5d1b223c1c6b68e051d2a3bac67785630cca100451280a51cc639ea97acfe51a224bd43928fff22d2430c7148d9b1b06342c8ed8489139e38048f98e5c9c0338045b38e5ca5eb38ac88b8d11238a34fc6008dbb2052101471a8e3b0bda399c82c931f1d1a14fc9908da725ea3c3c7018d911e0e30fc7648e950a823bac5a08f3d080228949228cf12616346c70c51059b5a2f2c8e28c01240e399c82c8e8d0fe644147f291f710320d047bb8a9f03e2430c6e18d2721fa36ba882d1c51802399c82c8e8d1a7e344488290c30a661c9476485291b5d37865968de09cc7398c228527ba38a34f46008e6720b249ec74653479bca386c9a3915ca383345408691c0a18b43147ef51c59c5647148fd8e8b240e2994900846524de45b46f6933f01ba4b528fdce2b222e471481484051c6a38ec733931f268e3bb48fd9057237a445c6dd8b3d15fa481c5328ab11cce4c7c82c8e8d226e43bc29f8e190e522c6c77592e7175233dc6828e5d16ca413c86b908911fe3eba58dd1171cce4c7c70c87f3179639749038a650e5236ec59e8e6720b23a345fc8e6516ca2c6c2008edb0ff6336c95d4b1b9c5636ec59e920714ca1ca45fc8e6720b23a34732904f08ca2d9457e8ab12052101471a8e3b0bda3a6c7129065226e43bc29f8d751d2a366c17a8d0921ae437c7d7809d0d4a2c6c7188de120c637d46bc92951c2e361c7a0504f96ca399c82c90ef02ca0cfc82a8b930ff634242008eb8963723fc6d68b3d211238c49098ce71fca128c19893390ef237b28fdce2b15fa399c82c8e8d23f636ec81484051c6a3e345ea920714ca2ac489b90ef1636399c82c8e8d23f636ec1759213209e0cfc82a8e6720b23a348fd8dbb167a47e472e4b1b9daa2c6c7f88afb252a13f40408bff26a6476c5828bb79b5a37b440c8bb6a09f399c5fc8e5ca3f314ec6f052959c5640a42028e351c7617b474d84651c912ede6d68fe5250a37b28edd029080a399c82c8e8d0a7e360c21189dd1b3638a468583a31996476a9a3d20714ca2ac49809347160a37b2984cd11261247629a3d20714ca4d1c903846514c94d1e937933f01ba2caa8e2ce2b2052101471a8e3b238a3be47768fb9268d45be5ff895522dd2b8669c8ae0a68f481c5329347176e481c88392951bd92ede2328c8ea68f481c53280dd16554a569038a6515622c12883cbc923f93b6e0948edaa38b471457f9107252a4d1c5db8e6720b23a348fc91c515fe4a5429f8e6720b23a349a38eeb25ce33dc67f920714ca333c5588dbb226e43bc786816509fa21447fe904f198e33946828e3ca3f33a5403891f8976f14fc73390591d1a3bac67b92e719fe481c5328ccf156236ec89b90ef1a6e350c5db816509fa21448678ffd209e35d46638ce51a0a38f25dbce2b0a7e399c82c8e8d1dd633dc9738b3d2052101471a8e3b0bda463c8468e031c364612867c53f1cce41647468eeb1b36))) (q (ReplayFast.packedGroup 6 0x3e2c5ab8e3d0d7e2ddc5b98ced25d62d348c38f19162a3d1444f846519213c666768f29156e2e0c71290651f162d5c71e86bf16ee2dcc78c889f08ca324265ece0319c632f46a78feb12e63e9a65eca971c6e408c605936523ae30966128dfc9fd734846a8876123ae30b47444ce39e5e3bf46a781331f4d3d6e6a38b57226a101471a8e3b0bda3a3c7ad8dbb17fe338c5c18e2507563fac91191ff1c1d3fae5ab9135080a2fa47c68d131c523a0c39983ab1da21cd47ad8bff1b763a3c68c8d471c7a0b445ba8b711fd61ccc43d8e8f1a8e2d5c71e8d211a9e35447d291d70b4e260477e8d9120460bd46288e131d1232f470d92ed22ba396c6d44feb9fd63cbc7af8c0d1c2636448118fe31a96311c8e6926710420c2c8eb8f23193641aa933c87b16ae38f48628cbd179a386c7ca8fd91cb64bb2671cca3259a46d48cc8ae723ae0f346a88c3919c637b485e915d1c36380c93390c11816408c6fe907ea4cf2e0c712926725c1338e5c18e2520ca3e2c5ab9135080a38d471d85ed2446316c8b38bdf18e6338c8724c9b930e35c47574e5b9cb6326c6f64cbd96ae44d42028e351c7617b471e8a47197a3be2689ce830e661cd47478d191a8e354c68990689eb73a3c68c8d4717d23e345ab9135080a3d6c698904922a63a3c6a3915516ae38f41688b7516e213b42c88da4a2ab394c8aa8e8f16fe2dec7278d4f1aa2366c8eb8d9f0b4e0bd477e87331d062e4a8aacfeb1946170c6f64f5b9c52354c6898f5b0e6a3a0c39990699e5e3d7c6068fe31a963124862830b21293d6e6a98e8f1a8e46648eb8c391b3a02247ad90690e6619a46069012a09334c45328e8f1a8e2fa47c68b831c4a41947c58b57226a101471e8dad2446459c8318e0f173a386c1d581d719464d848248d531a9e35447148fa723ae396c2d391551ca541265ab9135080a38d471e8f2f181a408c7d38ef904da109c8244d319ab63a3c6a38d3117d2356c7478d471f1a2d5c89a84051f0a38a46898bff20e63a0c43d8f489a63394c6988feb17fe4d7a824d2171c2534c66a38e4f16fe2dec6988d4f1aa23d246cd91d706c6367c824926b8b4e455617a8efc9fd71cd474187331e5e30341368fe29d1f264453c91d69f0b2d5c71e82d116ea2dc400884ed1f092fa6745930117d23c6c9998ccf16ae38f467f92eb19ea3a3c5954be997d2408c74593012666333c7f58abb1bf245546398de51c362d5c71e926b1daa45ec5a692eb1e561de46048daf001a2a5c7418f35196a4564987932524dd3cae3528f2a97d33a2c6f28e1b20c64c049998fe517d23a2c6f28e1b19f2418c7f2930126662aec6fc915518e645a46f28e1b15d23a5c9765169945249ba5f4c8431bd935ee5a692eaa047393c5bf8b7b0cee180c9074cf99d16379470d90631fca2aec6fc930122aa31cc9998ccf16ae38f476a917b169a4bac67c926f21ee3a2c9808de51c36408c999526b9d16379470d8abb1bf24c048aa8c7315d24bb48f18e8b26024ccc6f6926b180a0cb4937526b9d164c046f28e1b15d24bb46888abb1bf245546398daf001a2a5c7418cb51ab6321c93551e38ef234445e38c091b5e003454b8f03196a478c7b94feb96ae38f46738d4125d633fc78d4e8f9d16480455d8df922aa31cc23286a524de441c6f64ff396ae31849128c1d1c31413693d8a471c6139ee7488f6c9cc749ec5238b3d19ea278c7d98b8f21194c8669d81331e85383e5ef8bdd1c1d4bd65ef8bdd1a1d47365e18bbf1fb941f62998c0120f937865d28ba71f293cf68708e50a10334546898c8c99a7355424e90c697a340a489a8b5721563adc7488e8d22263db2556caad20c636b481e536194ca2f7c5ee93609aaf14ec2a18dfea5c349ec52392e0a34733ac10491a2a6132f2c3f99308a0cf022483351c388d2470a608cd031fdd4a6608889ed1d953a067458de4a47b40a42028e351c7617b474d8e2514ca31e46109151247a3c1c7c492bd1b62328a589ccbb16262faa764cc091b5d30367978c4b1ebd4cc681484051c6a38ec2f68e9b22a24cc486a513fa052101471a8e3b0bda3a6c7128aeb227d406678190999806426286ad029080a38d471d85ed1d36389483290d4a6633e2482c93310e66001c7418ca32031414e8298cf3181a326282cce6720b23a3417a826d1d914cc67338e510662399c82c8e8d223e4cc477e4d39a09224e284cc77910322f1c7b94b939a8a46625d4cd41233942567ea8db921292dbe73392070ace14fc82c8e8d267635d46cd8d0316de2ea45c98e3c9cc314fc73390591d1a4cec6ba8d9b1a06481c5b78ba914ea1a9c7e58b931c794cee7338e5d21bf2ea486f933b240e2ea43af8b3f1c794cee99d8cdb21be481c3cb862516d22ea47848e3d1736073c86589e51bfd437e90387970c4a2da497e8c3b16f22ea4733931f226e360433a842f095e009c82b8e3d1ca234140e790cb21be1d7c4f28a59003213cc78b858b1bfe2ca459b8b49169601ac5cd8e611e8e1484673909915fa34e468c8e811ab6221c699907724ea4a62740ce81184230447c692751aad34e681484051c6a323c69c85291df134ce81484051c6a38ec7768fb9165637b46a18bc91c2d4da65a093689a7340a42028e351c7617b474d8cfb19e2392464790631bca380c7f28e8b1a723e3259fcb6d167d308681484051c6a) (q (ReplayFast.packedGroup 6 0x36247478ff322a22d1464c4f539eb6333475780071c5e3da469d856f1aa636e40288f529b7336e47ea909517a614347ae4f69970638947b48c791eb633048be8ae320ca3e2c5798157192136766a98eaf1a763d7c6ce91d79042475a7b4cabf1eb53abe7ad8b57226a10147578cc91ed22d5c1988e1300ca3abc6c08f5b15c62e0c71290651f1644d42028e3d0cae2dcc5ba8cc51e4638a46658e4722f933167ad8f8d1d164c0455f93329ed33da46618cc514ca38a47c68ebe9ed32e0c7128b57226a101463c8b2b19963da2664cae3170638948328f8b16ae44d42028aed198e33246488e29155a3e347408e1a9ed33da47454eaf9eb63abc55f8a649d5f057c7ad8ae31706389462f8cc319823abc8c34f5b9eb63bc45328ccf19da2bfc592922306ce2d5c61b8d671d064d9c70983ab1da21cd47788ced1eb629946678aff164a488c1f69079034e3a3c88b8be91f1a44d42028e3d05a22dd45b88f6718fa24fc2088c4b0616208468f8fe31e46475c6248c47212a41ac64d8e28986f359c1d58ed10e6a3bc46768f5b14ca333c57f8b2524460fb483c81a71d1e445c5f48f8d16ae44d42028e3d05a22dd45b88c3719da3d6c7788a65199e2bfc5928367244530de6718d811ece091c410813323ae3f8c61b90c71b4a41aa6b3cef120f23d6c5328ccf19da2bfc5929223034e3a3c88b8d5b20e9488e5ab9135080a38d471d85ed1706389471e922316ae44d42028e351c7638f46b38ef91dda386c708917b19de35ea911cb2b1fca449c7769063169a386c9758ceb1c052c9683c91171de2408c6028b251d0600346d750799de2299483c8b8308ca39226d2cd83010a369283ccf5b1de2299483180dd1fc9445e6768aff1de229946678b571c7a339c6a08d4525d63c645a6917a99db3bc45328f5b19da445c6a29078a22f33b488b8ef114ca333c5ab9135080a38d49118f851ace3ee456493529f0b488c67691171de23d6c7f2906322c23c62564ca651bf6301c4218deca447488c6c88ced15922bf47788f5b17d23e345ab9135080a1cd474193671c263e147ff8e28a6a733b47ad8ef120f229927c2ca6516ae44d42028e351f0a36ec9a98ef91c3629948318fe5023644ca9a9cb831c4a2d5c71e8a4726a64814893536785ea09b47d25223a44633b488b8be91f1a2d5c89a84051c9e2dfc5bd8d531a9e35447148d9b23ae367c9b385a71de2299474187331dfa360489952239eb63bc45328ced244641e468c9117159235249b387351d0643141c987331a2a3cbc7a1932b10123dea79ac1c71f4541e66678b57226a101471a8f1920c63f946b38ef91452323a9b3cced222e2b2457e8ef114ca3d6c9b3522399da445c9118e8315922bf47788a651eb64d9e5c1846501ba1a949b352239de20a749118d211a9e35447d291d7026601ec3708e88a4471ccc676911715922fa47c68b57226a101471e82d116ea2dc47978f43264236044108fa523ae30dc85a8d83012a36966d28e28a22f3bc45328ccf1eb62d5c89a84051c6a3a3c78c90631fca359c4cf911699db3bc48118ced164a3a0c00692bc99db33b49118ef099db3d6c5c18e4920c63f9477880dd14c9488e2328a6495933bc45328ccf1eb62d5c89a84051c6a2e0c712915b22ba37846b38e1b1d063be45928a291c912c966a08e8f180a37ea778cf5b18be037477851d3a0c636b465f91d298bf2e0c71290651fce32fc85e915aa4ef19a4882529f98024a7a6b3cb571c7a33fc67a92eaa1832d5c89a84051c6a38ec7768fb9197e44e2899cb571c7a0b445ba8b7122654cae6c08be91f1a2d5c89a84051c7a0b445ba8b710e9a44cc7144ef19706389489490651f163bc48c38af319223d6c0ab8c789de33d6c5c18e2518f244a48328f8b16ae44d42028e351c7617b471e8a470d7e09245bb8b73169a2bb46488aad1c363bc45c18e251eb631e48118d411706389489490651f162bb46488aad1c362bf45ab9135080a38d471d85ed1c7a1afc5bb8b73124a1d1499590e721823a3c875800d1d062b9c6b392771c0633bc62f4ef19e323be467a89e325d63bc45928d81211a36445648e8f1a8a338c8da4ac99c060e6c7a2cac91e8949de13e9276a1832e0c71290651f164d845684c5f87363d12671ce831c0e338a757cb831c4a41947c58af302ae32427adcbe91f1a2e0c71290651f162d5c89a84051c7a195c1688b7316ea2dc47ad8d8100ca0cc40af8f231c2638a46d28eaf065e0e8c532917d2252391a7adcd5b1a8e3d6c62f8d111e91391e579849919220ee472353399a221de47a44c5f9ab62d5c89a840517d2351c7ad8c5f1c26065c5e58f8d1c7a0b445ba8b711ffe4ce47148d830b223692671c73319c53d6e6a38b57226a101471a8e3b0bda2e0c7128e3d1eb643046d6922322ce418c5a68e1b1c923c6458e902325d633b470188650c1e41e454b8cb51ab631a2860d0c1229642f48bb86a51bd93c665c18b57226a101471a8e1b1c923c6477c50c19eb6351c5ab9135080a38d471d85ed22ba31bc70d8f192182408c79a8ba5174e3f6c3928ec9190d3cd67ad8b57226a101471a8e3b0bda31bc8ae8e1b1e6a32f46f64f19963a2d5c71e8cff19e64baa65ecc8704460cb47634f35a046351c5ab9135080a38d471d85ed181236bc54b8ea71e6a38dc65e8b1d1e522adc5c18e2520ca) (ReplayFast.packedGroup 6 0x3bf27e3cff3148e33fc6dd8b691692392c8468fbb03fe43647e35173a2e63a32869d0d31d1935d67f98d7498cb31947464c419fe63102562cff31589443e7f9910ea46b3fcc91a5221a4423a32732ce651d194c567f99314a487490c746521f9fe6487a96fcff325bd368e7f98da29d333a647464d9b9b363a327e0cff31f8141467f9905096b33fcc5ac4b859fe62e127e2cff31f8938867f98e209d2b3a5474650dd9fe643727e1cff31f852d5e7f98fc69d733fcc75c5111a2223a32775ceeb1d1938ce7f98e329fbf34447ef531da63a3c6a60bcd4f1876127485a529f8c06300483f4d359a6a4a7a571ccf7168e42328b8c66522e221cc7654e4f885e3d92918c63d1a0648c275bd18d1c4a43ca889ce8d22263adc7488f6c9eeb3fcc7ba4e8d9d1a3fce7f98e4f15c6305c5ab9135080a38d471d85ed1706389471e816f16ee38bc6ad8d2716e6394c5bf8f47157e30245d28ba714ca3a146d3800d0e4a2a5c7818fdb196a4d3c2898c6912023aca717d12922a233ec5a280c7193211947174e859d0a349c5bb8e4f15c6305c5c18cfd14523d4c7da4e859a4e2ddc7278ae3182e2e0c71290651fca323474290629a4f356c6938b7b157e2f1c7a38c091c9e2b8c60b920f18be33f46294d27957e2f1c5b98e5316fe3d1c6048a9f03e2370c6d78d2721860b9c83e8fe2a41f20647b94b7b96e6394c5bf8f47157e302469f8da7001a478c8cd4b7f9e8e393c5bf8b7b0862483a55fcb77157e2e0c6f693411b5a299483184651c912dde7278ae3182e2ddc5b98e53218200347818ed51e8e3014966934110da4c5a5bbcb7719fa314a860cf47180a34f47278b7f16f64af4774920f8a52483a76ac3ab1d0600347a38c051a7a4af4774852920254d069a08abf170638945ec8bdf15a14d065ab9135080a38d471d85ed157e37b462d8b831c4a41947c5934096ef2afc5c18e2520ca3f9c6f68c5f1e8e3a5c87b915a96e72b8c7279243182e2d5c71e83ad16e62ddc50a8f0896ef393c5718675182d3a167a98cfb1c912f0e5e18bc104d52afe5c18e25157e44a435285c31c5d42be4ee90aea3cf2aec6fc920123cd3d4e6678b571ea638f255fc6a514c93d1e5ab9135080a38d47a38ef91f72386c81e8abf16ae44d42028e351c9e3d1c77c8ae3182e3a1467d8c8f1c763bb46788e111f72386c5bb8ae91daa42f467e917916552dde7278b57226a101471a8e3b1e8e3bb45718c171d0a33c47088cfd16563be467d8c8f19ce386c8318b77218232244aa86cb034e47646888e8310f631ea742cb57226a101471a8f471f723be470d903d1c763bb47428b571c7a321c6c49135080a38d47a38ef91c363ee481e8ccf25d62d347278ae3182e2dcc5ab8e3d075a2dc47668d811e8e430489a84051c6a3ee477c8e1b207a119435290189d0b03745954c8796ae44d42028e351e8e3be470d90631f7240f46678e3d25d62d3464490c11c763bb45bb8c8716563a147a38f1b16ae44d42028e351c763bb46438b2b1c9e3be470d8fb9207a333c71e92eb169a45ec7c68ae3182e0eb432b8b7316ea2dc46c08ecd226638a4113818f1c263c8c24c80311afd3a166ad84650d4a323c6f68d4326be3a1499c4c8796ae44d42028e351e8e3be470d8fb901ba40f2629ce4f15c6305c5ab8e3d075a2dcc5b8842f142a3b3280ccc8f1a8640627a3ce4f15c6305c5ab8e3d075a2dcc5b88cf71fe6048450a8f469e33278c8be4f45a59a4cfc7418de096ef2ddc7a28b7717fe393c5718c1719ee2cdc5c18e2516ae38f45238dad20c63c646298e4f15c6305c67b8b3716ae38f45238b03211a04847f94c53a1e62c440908ff29e8b2adc5ff8e4f15c6305c67b8b3716ae44d42028e351c7617b45c18e3d02de3d147278ae3182e33dc67f8b571c7a333c55f92ea9e8b299471791511932031c7f94b7796ae44d42028e351df23ee45bb8e1b207a333c7278ae3182e2d5c71e8cfb1e8a386c5748c53174e300c6434f459ea645ea5bbcbff191d3d4e5a68cc725d52c46588908c9eb7351c0af8f2e95c72b8c55f8f5a98a7418c62992ec95c73d6c66c8ae31c5e3d4c5ab9135080a38d471d85ed155a386c7018b571c7a1afc5bb8b73158e3d12717cb831c4a41947c58b57226a101471a8e8e9ea73d6c5718b831c4a41947c58b57226a101471a8f531c5e3f546064e2f9c5e33347a98b831c4a3d6c664918715e62b8c8328f8b16ae44d42028ebf1f1a38a46658c91155a38d471d85ed1ed2454466c8e3d148e364481190c116862c449154e2f9c5e3abc69d8f2f1dfa35448eb4c0d957e3a3e64890c922a52c4658890889ed33d4c7b48eaf1a763d6c66c8b831c4a2d5c71e8a471d1e30347418d1319c64d9c6648d912046384c8c390c105d642345a48ff2981b3a3c8da4d9d9cd231ca666ce2f1d5e34ec7ad8ccd1aa636747978c0d1ebe0b644898fa506162f4c6248f589ea73d6c55f8a64a0332d5c89a84051c6a3be47dc8e1b1bda4bb499c901910f538be7b48eaf1a763d6c66680071c5e3d4c6ad8f509ea73d6c7a987331d06001c7b48b57226a101471a8e3b0bda2e0c3658ebf1f1a38a466591a51faa42547f980071eb62d5c89a84051ea63da43658ebf1f1a38a466591a519b238f40b78b4508a6326284ad1b522a13f567ad8cd916ae44d42028e351c7617b45c18e3d02de))))) (q (q (q (ReplayFast.packedGroup 6 0x41947c5913f226e00343928a971d06473465a90d51cce39745a58b372052101471a8e3b0bda3a6c7129065227e29947fc80dd2301435686a815701ba324286ad029080a38d471d85ed1d36389497a919b1a1e43545688bcd179e21b463d4eb9a2a2392483185331b5a37b440c8eb91ca1470e7dc8c211ac237b45e48e169d73071c53689eaa417418c8e98dad176237b2866d053189a481c7338e5d0f2e2fe45b49029080a38d471d85ed1d3649ec98f913721de162c33789e5219a482c75c92071cce39745b48bf90f2e162c9059053189a40a42028e351c7617b474d931f0a7e4bf499d8c3b1dd6470c06e8e2b14ca415c8a88c21093a3dbc39292752579470e829853f26763bac733920b268e4bf461d8b89189a40a42028e351c7617b474d931f238614fc99d8eeb240e399c72e8b6917f21e5c2c58ee91a8244dc93d866f219a27946269029080a38d471d85ed1d3644fc82a8f8922a239245329063160a37bc6d68fe5169a37b48f192eca0ab14fc99d8eeb240e399c72e8b6917f21e5c2c58ee91a8249ec97e8c3b20aa0c0489b866f219a17ec626913f21de31ac29f933b1dd6481c7338e5d16d22fe43cb858b1dd24bf493d91370cde43344f29053189a44fc8778f8f247a159c6f78cdd219646ba91ecd4f2052101471a8e3b0bda3a6c71290651f1644fc91e90e725d131ae6358ffd169a2b7c5158e7719be40b28e1d057093a3f447b78f890e4a323c9718ef89d733a5475c8d01238637bc5328f3b22a230847c68c051a7a302c7148f2d233a3fbc3fe90cb1c3230e46ac8dfca41744dc81484051c6a38ec2f68e9b1c4a41947c5913f08ca13a46484e2ba0aa0c04337913f240e44dc87789ed1c56026c9054e2b9c5645c47d84c6b9a9e19948b88c6b1b02360c8fa4defa40e399c72e8b69199e2b746f75053a40e399c72e879717f22da481484051c6a38ec2f68e9b263e49ec877853f1ade33fc5a4858b0cde27942fd905520a640ac6b08ba1240e399c72e8b6917f21e5c5a4858b13ca2cfc8d74ba19dd63e245d0902b226e49ec8668e671cba2d2467f920716d244fc8778cd7240e399c72e8b6915be18f48168ce11fdd335e7d88b1119b6335c8b54ba19b363f0c61e8ba120b240a42028e351c7617b474d8e2501ba23a478c50599dd23f4482b516ba2d63fba626d2071cce39743cb8bf916d24c7c89f913721de14fc6c88c4d20ae416477590df1aea366c7e58b4919ee162c4f285fb20aa3044815863d16223ec27e5c53f1cce4c7c626905720b23bac72e90df1aea366c6818d0124ea36449038b6924f644dc6108a65199e2dbc7e58ebd0cde2794829916b01ba35845a58d329d7b40a42028e67263e313482b92751e363e3429f8e5d20b23bac86f8d751b36481c6c88b691a0630845328b6f1f9611a47148e351df2386c31e92ed1d2a3af47dc8d0117f23c5c8d48d611bda206413091c0989b36449038e671cba1e5c5fc8b692052101471a853f189a4cec7758f071dd23c5c2c591a91bfe2c9c59b8b4900d6358478d8fb918423e247c68ded22be3a7c5e482610dd632ba626cd91240e14fc74a8d75189a31446cd8d010d4e3984783901d1cce39745fc920716d240a42028e351c7617b474d8e2520ca3e2c89f9137168a3c5c4f2809d1fde382466d8c9908ca324280ecd611f122ffc73092070d4e34047338e5d0f2e2da481484051c6a38ec93d931f226e407433789e50bf6415486691c31fde40ac1808cdb19c2342470c8b731cce397489f913721de31c49068ffc96e730e477692071cce39745b49029080a4c046f2926f1c36474c81e8e9315ba02246f78e2916922dca80ed2071cce39743cb8bf916d240a42028e351c7649ec2c591a916923bb47dc8c21268e49bc6f6861b1bf6206480e4ee9a40e399c72e87972052101471a8e3b227e44dc877866f0bf64154815830120a63ba45158ffd0cca4a6489c8e671cba49ec5a482eb174144e67768fb9184249bc89c8b2b14ca4cfc3528dec9dd314fc99d8eeb1cce397481484051c6a3ba45938b4b169235847dc8c21268e37b45e48e169dd3415418085fb2056481c7338e5d0f2e40a42028e351c7617b474d8e2524f63ba489b927b0cde43344f292071cce39745b49029080a38d471d913f199e2b746f78b0519fe2d347768ef91f72308470d8c8f1bda3c749764ee994ca30845d0920d04ca461a829ce671cba40a42028e351c7617b474d8e2520ca3e2c89f9137168a11945328c9120a630826b0d2071cce39743cb8bf916d240a42028e351c7617b474d927b226e45446478a651df2333c56e8b490b1619bc6b089e49cc3481c7338e61039e46ba78ec61b240e299478e80dd165544262118bcb1b5e4ba48848724a5d330ec5e5842325d1398629f8e611dd52afe30d8abf1d0600346ea8c051a7a36bc77486031f512afe6ad90fe9e8f434c89a4b7f8cee46726e7d2f5001a373a729d0f72179468e5a391a296e73e3478d4ec99a7e3b228d4cb4b16d246a2858cbcb216149a67418d910e663d0a642ca651bda4d8462d8ad121ca2f646424ae399ee2d1c5718b1124d12efe5df8bc11ee5319691092f918c9349e7018ef9084e4b82717cca10ef2372a765cecb160e2faa5bbc00d25c53e565d38ba51a923e5271ed27b148e38847198f0d1b3d2e0e71d85ec9d1b30f46d14d399a72) (q (ReplayFast.packedGroup 6 0x44fc2b38608a15f2bbc57a90f29cf7399c73d914d1fd1489e91391349a2b2f2c68a90aea507332c9414fa39756388271fd029056235f25d5ce8d1b3d2cbe6268e6716822d946688e3b1c6a14ec60d92e5080a337418a8f6d1f762eac597531d989a2d0418a853b25c92aee8d7931f2142415c6a28dbb16da397455d861914ca2b741df8ae522c6101471a8e3b263a38fc5a58b4901ba4a7c7768fb91656441c6f64e3f9b762b741df8aaf027e38fa98ece671b7646bc5b6931f2142415c5ff8d452332397430c8abb14ca2b741df8ae522c6101471a8aaf0e6a346466887331f2a37845e5931d16962d247d18ded157e3ee298ed31d189a2db4706813f1aa634542c58d911bf14c7671f8b5f263a3eec67f8abf1e354a7e0068b7f03364a7c7d2523b969a48ea98ece671b76003458f90d91fba30ec7d28b8916fe4c745ab4e3f9cce36ec5b6861915ca33449308cdd1a1238fa7d1ce3b14ca2ffc7a28e971dda03745954abba35e4c7c85090571a8a466472e87351b761ccc8e98abb2362386c7c68d171f46399c6268d4523321cd48d88b6d1c7638d40e78445080a3db45778af515ee2be457291c720ba2ca456e8c911cba387409f8e570b16354c6c88df902ae42027d1d1570bda389c6f28e671e5236ec30c91af16da3344399800d039e387409f935919ba342455b8ae522c610147148e3f16923bb45bf8fa5187619a43018f6e9c7f399c6268dbb0c323eec2c590d90a862d5a55bce67189a44fc09f935919d2073c7948ab70c322db45948add0b1632446c893651b0238fa68bcbd917ae3f62572cb0515c9428685091af263e36043a683311a2e3e8c745930116564ccc514926ea1431ccc93590a104da3e92850c73324d64282744c8211d11306e7338b650e52306a6e4cd4f04da3cba696c13f1cb9428660b8fa4955b29948e98e9b1c913e8e7c68fa30e522ab471d85ed08ca42847338e1d1cb9428671484051eda3a6c72491229f47399c7c690d322c610147148e1d1cb9308606e8fe6a1a743b48d690f1124a3cca68bcd17235e29943948a651a8a46646ea801517fe0cc48698e8b184209846d84d178e6626a46a291990e6a1d341988d171bf2091c6a78fa5038e0eac80288771c0e26047d190a1123e3eac6968dc91baa2ffc68c85d9156635148cc873523620eac7118dd513022ffc68c89a90e660034345932d185e35148cc83ab200a381c4c08877038e169c7d1887f214130be7f18c2f1a96353c5e08f431fb220845e690c495673e0c55984ad130a36ec89683f71f392ace55984a5022623ac9368dba9bf3351468c8f430b4e20847f18d4b2189345e5e68d1717b23f62617c733067a30bc7f18bf79a9e3d0a617c821185e091c83d860117ee42e47f14abb957637e47ec50d39cce1d344d487331f1a305c72e8b65027e387485f8e2919d210147a185a721a52ab672b8ccb155930869808b2b108637b2706ce67160a3e3470e8eb11c52458c2024aada05238d472b84051a1a3db45a78eaa9b632f2440c83411e214cc61d68e66989b232c7334d759396399a89bc6571ccd40a61688e669ccb1f6c7334b05890a399a89fc0f71ccd366e5238e66a40f1afc7334bef82de399a84fc7651ccd3d5e6a3833119623d3c6348f57140a1bf45f7909e9ccf399c72e853f240e366c89f8b051cca40a42028e351c7617b474d913718023504733931f240e35d482b8c4d1ab6119406e8e4926623fe46d892e29b373bac31286ff1b3544fe5828e651a82313481484051c6a38ec2f68e9b1c4a41947c58c8521d600347818b051cca40a42028e351c7617b474d8c011cce4c7c9038d7520ae38948328f8b190a2f241a08d5b19292c1689f8b04a26f39946a09029080a38d471d85ed1d3638948328f8b227e44dc5568c910d4a418c6d691d31cca399c98f92071aea415c6268ded179230241a08e0d21d53996733931f240e35d482b8e5d1cca40a42028e350a7e3be47dc8c211c3640f48298e671cba481c7329029080a38d477c8e1b1f721a9481e50539bda2f2460183411762005482992071cce397487786250dfe2dbc7e150539baa3bac8ac8465191d35d67338e5d0a7e150c1e98d9b9aea366a903cc4d1cce397481484051c6a481c29f9053219a2c9c59b8b4b168a2fe497e933b18763bac9a38d6120a6399c72e90cd168a14fc5fc933b1dd64d1c97e8d4f1876352c5a58b37189a470c7c48d0325c600347538dfd1d062e4c7d04d619f7230846b08ded179209846ef8caf0e6a17e47b74d039f12457c741800d2579470e61d9029080a38d471d85ed1d36481c8a88e4920c636b46f68bc925c600343928f031ede17e45d84bf99cce39748668b4520a62fe481484051c6a38ec2f68e9b0a7e35d46cd91c319ce4d1c7758d031a6634fc69e91511c9229948318b6f1fca24f47274d339cce414c72e90cd168a2d2c5939029080a38d477c8fb91842358470d903d01ba34ca8e1ce671cba43345a28b4b164e414c81484051c6a470c74a8e671cba43345a28b4b166e313481484051c6a38ec2f68e9b24f64674006903f1d7231348668e95233a003481f8ea70a7e35d46cd8e671cba2cdc903879717f22da493d931f21aa2fdc61c8e191f42073c68490cb13ca37fc6c5853313021e1a86acd191816399c72e90cd16962cdc81484051c6a38ec2f68e9b1c4a) (ReplayFast.packedGroup 6 0x2cf467f8cd10ff606bc18a90891f76336c56190bea26f3fa47f68b451b1230ec7a39137187607fc56691231ee944de5668aad224631347338c3b1eea34246dd8b41199e2ce43fd90bf062a2b0c73f4acd9d3639245a29134a53742bc94d4f1f93222e4c6a2874d1e3d2c766268b410802223c3fd4b4598762fbc6268e6719ba36ec2698b45163a2ce47a391e7159a14ec6268bef1cce44dc7a38b891672479c2698dbb167633745a28d69094e162c14a831507a623ec79c8e8d1eea3c947288b5116a62bbc8f090d321e243b48d98a090de638d45638acb044638947fd90ba959b39045668e671e8e2c7459c8ce719aa33ec621911305ea13a453291531d8e01cc6c98d0f15d62bc45bb8eb6959b3ce464c820f052a43c47638e7f0ff63dd45668b3117163bdc6c94ffba31a3fec6f3909d00a2391472151e797de31345a284d319e6326479c8dbb19ba0a5487887fb03fe3dd2706ce6702be3afe70e8e5696c7134c89a4d8f9cce363c71e8e8d005a48c2830ce6720ae384c8558abe9987330c66390609f27144c4aa8f9299bb399c5b28dbb1682333c2698ac1217e2af466d8cdd16c52e5e626858b172e129a7c6d02919b6336475552019f1a4802708d10f10163972900d201179238446cd920117923afc6b68e0d23ce3a2c6fc90871ad6356c6cd920117923afc6b68e0d23ce3a2c6fc88191ade300c7b9872d20064cd457f91851b362fc40388bc9180620647b98f030bb235b46fc91fd257249bc5a1908924924b1c6c8834106623e0c24e8c64a58f415c9638b871f46223c9125185a30a379470d5335a66a41ec5c4917b165647f4942926f0fe62d0c844924920ae3e8c0ff9224a10f421c8478b49168649bc70b8d451cba49347108e3300e24be2963cfe3153d3afe6cd8bef1cce48047068ebf23ce3a2c6fc8819199e33fc60192c724e62fd458f8df3155e2cf4871918f250e49bc59d8b5f1452356c55e8d8916563dcc7dd8015171a38dc72e92251b463a3482b8e3d1a8e0cc46e44aaf9cce48047068ebf23ce3a2c6fc9273155e333c6dd8add170a49bc58f8cff168637648b292251c3230746305287a5c247f4595904d230a379470d4b8597ea47f48bd8b2a955f383475f920123ce3a2c6fc9273163e37cc5fa92c7155e2d0c93791fd01ba2caa557cd9b1cce36ec56e8ccf15622abc67f8fbb1c9642348438b8d13ce08245c292871f5d45967338cff16924592926cd9b23ce4804130861b1c1a3a2c6fc9335249a4a44843908f16924a4c7f9910d23714a4e91290569be7480470691e71d1637e49398bf51c233afc90091e71d16356c708881918063dcc00a8dd51be6479c94992009be72cac5da8a2924dd2ed669b8ddea527382c5709334a2f723a44f1917b1bca386a6fccceb1bf23842939d2011d16479c40c92732526415c5da8df31c1a2f9c69587791b362fbc9038be71c1a480474591e7103249cc9499057176a37cc8c78d9107be2cf460192c71b62358c28993351e8a4264937801513323ce45af8e3718da362472e8d8d09863b8a6d8cbef176a480470691e71d1649cc5f3929320ae206460192c71b62307470c92b5258a45bc1d58c3123c94ad69378b5f256a3974719833118d221ec81f8ab9186218026d8d2732526415c9008c0323ce2ed47458be7103236c493792c51e8a47fc8b783ab06ba388c802900f214601043004d2ba5c22cac82691851bca386a771ce3306623bf26f9c3411be536c670692c718c22d7e6cd918f03fe223c5af4bb5a4023afc8f38e8b24e64a4c82b8a6d0c362eec5da926f14522cac6018bc91b621cb400a81f1196a3b8c68d8c3917fa348e6918d2a9be7300c6af826b1792388c3968df324154a4e5f3920123ce38349128d9b252629b47485293a526463c0ff888f1f454a4e40c8c0304d62f24711872d1ab63dca7d1cfa3263d2d7e5f78b3b09a62d647e14be7a402479c40c8e8b180638441b88be71d7e3a2c8f38e0d258e2d7c6cd8e6717de2cf47088ccf156233fc09480c1027223fc94991c51bca331c56d8e1b1f763f14846918522f249bc79c8b5d20362e447df90db1f81406e5ae8b591f852f9e1358bc91c461cb46ad8f7296bf366c7068e8b1c22479c9008de51c362d7c6cd8e8b1bca386c7068b3d210e384490091e715d22f9c570918496bf45ec9768e311656382e3bc90991a22382c00a4b639cce2fbc5b18b5f20353f167338139167a333c67f91c515b63eec6638129171a3f1486e8fbf16c64142939cd9b1cce3afc74591e7199e383467f9201258e49cc59e90e31c2237e49248129027247146638adb176609946388fbb1f6642345ca8ac51f8a41bc86e8b631f7d49ce74591e71c1a48049398cf519e62cac883926ea4e7399c9008e0d1d7e36ec5d98e8b23ce49cc6a492ed1bca386a939ce671b762ecc40c8c0324e649bc5a192491bca386c8bd92ed1e3608245958e1121320dc47824df9980633d46798b2b24de45e47a252499b36492278dcd9b1c6249cc514926e9c1b383478d4c818ef24952706d2011d7e479c7458e0d21ee49bc640800d1e06356c8cf4e0da66a3afc745920123ce3a5c232926e990332045148b2aa4033afc90086a51bd9471647f91c49d7f299475f4b17957e415a5aace651c6a319c2028f6d16a22d5458b4abf9c664c7a683d0291afa3aac6839110a27f))) (q (ReplayFast.packedGroup 6 0x207c97f8c6722262f248a19135153e3c0c70e8dab1cae299468a932c9b67389474d85ed1c7631d46dd92ff1682444c5e48341226a2d946d58d7d16c643c427487511b223ccc6338db325792fee7208beb17f64bfc006914514ca452e8cd92f525912fae5f591129b6736cc8a1532da3624b2279fd1351bbe3fb479f8e1d22c643847b68c091abe36ec9018e411cfe4b7c8898d41265a003454b8f031c6e4d9472b8bc9068238ec7bb8bb10bda1a348cd8e269bbf30246af8fed1bbe3fb48a28f3f1b7a44dc8a58a65197e3cfc8f091571812350459d8e411b5e1e5c5b48a971c6e44d479e81cf156e2b926efcdbb1682377c8b18f6d1ee2350490f92031c824cb40068a971e0638dc89a90e11c3a4d945e48341228639cc3a8881f1af94d966a9874d26c9480e63a853b24062d9489a52039682480c5b1909b87a63e8a7b8cdbb168231d4889913516ca39fc586c53b24862d8a73fd1631c423db46dd8b4118ea33446d58b651c3a4da47d18d9f0dfe4b3c5c783151cfe2c347b883c72135377e63a8b5115de2bd45a78ca525fe444c6ef8e9b0bda38ec5e48beb1c820d0489a8e511b5634148a68e1d14ca454c8a590ed1ae213a472b8cbf20ba3ccc2c28d3d13023bd44368c8d19fa10bc7b28d9125c60034781903b2082450c6974ddf9c4a43b46d5913497d714ec5f54e53974e2e9469e8e531d2e377c7378f98a5ff38bc5fd800d1d064bfc5fd8a971c6e003478191371a8236ec5a08c751c762f2489a8f3d16ca387472b8d5326ca1d34720853b213e1d4463386eb22854bfe2f68e9b1c4a43b494d915908ca39225fdd1371a8230246d74d69a3c244dc6a08b7f152e38dc89a8f3d1c3a169c72b8d5326ca3d0c0af899121a544de33b860322e536f688990ab22692fae33a924317d52cee6a08c7521d62a5c7538e3716761c9461d8ad51b7a44d259dcfa7226a3cf49ac928b0b4e33a472b874d196136f69458e569e7f3ab47188f3f1a8236f463a8d39226936f67ba8d4f1b7a3cfc7ba8d4f1eda3e8c6a08e311d5a1e5c6048c750a86355c5cf8e911b5e1c9454b8f6f1c6e2cea6dece41093a36f48754b3b9b063ef69b28d8117d53cfe88990ab226938c68b1921f17a145167f68eb10ace458c8a2921f1c62444a8a2cfed0ace3ac48a28d411fda3ac47568c091b5e00343928f031e7e3fb463a8d3922693cfe7ba8f6f1ab63cfa8a2ce7b222534e668493589e7f2f2479f4dfd9aa237f2718ce7b1fd938be8e98a651c5e444c7f68dab226938be8919163243e35048318dad23a6299435280dd1bda3f948f18e2f22b931d609f9134a417418c6d68ded1792482a7cac5ed1d3638927efcba7174a3f6c7ca8fde9b933a0c3998e071b923e9c9358f3c9d8f03145aa51418d4e4502930c3bf24c143166a58d191a8a353c8624f1f9aa63c7a687ca6500e63b1c6874c999932305c39985d91e7a44d48918ca5214226447f68b6523ce2ab47998e491d3617b471d8c1b1c3a33a472b85850e9a32c46a3912b06823d3a998ce3d005a3a3264ccf3d182e169c7a3512583fe223c7d14d75a0ca3f9c826928d13c643ca895d12b215e210c6f64d9ba31a463c79351a39b36468a8d4cc4d23512b8e6cd8ae29d9735d476551719aea45c2589cd7516253f1e7e38e669623366c5884e4d9b363932918d2311ccd355e6268d56a6d331349b4518f9b36463a791cf2324014b3e9678e669e1b366c7864bb39766399a621cc431ccd49869308e66a5174a2c7334dab9b56399a855d0ab1ccd45368a68e669c3b38747335359a6b2399a78bcc4d1e2d438e6cd90e2a6074c0c7334ec19aea3b02792cf251ccd3fce6cd8ff32249480e6269202a323366c8c84d7d989a4b92909cd9b2425497e92f8e66a42f485c733522da45a399a940d2811ccd4a366cd928ca47348e47335147a28e399a85fd0bf1ccd45068a08e669f673ecc7334e739ce64802714ce29240136566cd8d949c97366c7254e9f9d3e48027e4cfc91ccd2c167dd8e669e6331347984eb1960a3ac2814d0291af92fbe5f78c98a11f366c847508d9b364232845cd9b21153d969988f64a113366c8444f09a6623c22755d0291d552fae6ba8bea9ccb399463a5235989a04525b1cc4d0b1532ee6ba8cba9bff31346ff4b8f989a1fea84fcc4d094d31fe84f8c7e994f40a471d8e57194e332c1d18f75171e35f266eccdd22692ab65f78dbb16822ab45b29134955b2ab40ff8f7521e243b47998b6319e63262556caad23ce44d2556ce671b3636ec8c78a6523a62d047998aad1c9243b42f68f2722c6489c7ba8e3b246a366c3708dbb1682360c59c917d162238c467b8c7922260cc417a81331a72362c3a88c6710fe247c8a25235a59e3f2491a91131f7a395c17a8133035e1d342c28d39989a04543fd8d791b1234e47a74b399b36399c6dd8b0d160e422c84681391e493afe7338e3b24d61d3475f4b45989a399c6cd8fe9168a3ccc61d8f47038e36ec5a08b391b1230ac59d8e671b123fa461d8b39168a2b346c88e1103fe04847208f752226264489b8f330bda42bc71d8e1d1cae1d346b48bfb06824bfc92591929ad31a946f64b3ba26e299487685ed23a63dd471d8e491a1207fc8c7858b0ff63f247938d79035e1d443708e4d2116422463391130c5a33d47208c79123e0bd41989144959b31346cd8e671b76) (q (ReplayFast.packedGroup 6 0x426a7bcd1d314ca418c7bc80dd1fc938de40c8c031ee53de67bc8e371c6a10148318dad218637b489a91d30ef2448c71a84051eda2db45e88d47244a1e5c70e8c751cae34e40af8bc91f462e5c59b92b924fe4572861d1d30d4a29927bcce371c6a10148e98a651ef236ec8918e35080a43445e58d1120c636b48e98a650fe6430c54f90990d4a37b27bcd15d1ef21a948e991231eda418c6d68ded22ee0cc47b892249ef336ec89190d1080942c63f990b09c6f38dc8e98a6520c63de406e8fe49ef3418c6d691d3220e37b48e986a514c938de71b8f792672404c64791d308ca2992647cc8f1df2474c5329063196e474c5328ac1191e36045ea92ed198e38ec2f68ae11766390420290611c521f0c7558d0d1c252b868e98a65158236045ea92ed198e36ec5708e03231e438c9708e4120ae2c1c202931f24de38a40af9330996f03747f2506182be4182998d331157d49be7558d0d1c25404e8318dad202637b299cd1d314ca418c6d6933923a6299471b906301ba45dc7f253398d4a37b27bcce371ef2474c2899339087e36ec5ea92ed1c7617b48318dad24de3bb465b8c8f1a4e38dc8e98a651ef2418c6d68ae10d4a37b2693ce031a4e463c6f68d9117920d04601877922ee482c198835d044e1cb454f801503e23c0c8038fd31ba232d469190a7183a29b46a6900b018a2f1463b8dd7007a403c8c450a7a0123f848538c3919a6346c8c48bfd0a82137c7d5500f80e2403a65bd1d308ca2992937d1d314ca11949374f79a3a6299483180dd1fc94ce671b8bd525da4ce48e98a65198e418c6d68f792672418c6d691d314ca03743528fe51ab637b419884bd179232da7bcd0131bda12f45e480dd1fca356c2898f79002a32d46348d81044e341c3e18e2917a21012683c5671a0e38a49418eab1a1a46ba683c405222642ac89a5013a3a61a945325339a0c636b48e98a650682382e3528dec9c6f474c53290631b5a38dc3528dec9c6f38dc705933922ba300c8e990990e5a35946af9063176e108c4ee87f31b0629948919013171243442028e290746332c68384af0b222c5a99cd15d1806474c84c8d651abe418c5db842313ba1fcc00a8cb51b06351c99c8d8123a6299489190d1080a38a41d18ccb20523aac6d18d0d235d43467b68fed240639025fec6f92026071c7f08d1b9a3630e45fe4e0b9c6e45748e987791abe34446b28ba720c6300c40c9099176e382c3968a9f002a3c0c6df842321a2388c65a8fe31e9244b46a38c7b177a2eec5dc8bf31fbe0d146a882471e6a3f825dccbbb1772315c216512da3a638dc601915d1aca357c8318bb70fe627748968dbb213200548198a9f08463d2465a8779178e34446a48f37169e285c63d8d251fba2c7c73d4f499c6e45748e99099153e35946018d5f20c62edc2118015196a36ec89687f30ef22f1c6888d491e9234946a38fdd163e2d3c73dd1d314ca2b74667916508ca3be46474fff9c2238be82b912524492d3e9128e5d20ae38cc92f8da29c6f418c8e98a6501ba3f92718c8850ade3cbc7a188091d41471e7f691c71c6235049b49134a5c71bfc7d14e31a38e3db48b18fed1c6236ec9018e4125be4b8c54b8e37238e458c7f68f6d1c6236ec9018e4125be2d3c2328e2f1ffe39ec7248e9b0bda38ec89a90e11c3a4da49b28e569fff3ffc5a78ddf17be389474d85ed235a44d273dc00d25ea3a0c3928fed238e30045fd936922692f7e3528ad09fff1c947f68b4f08ca38bc7ff800d23363a0c39291c71fda30045fd936922693ffe7248e9b0bda38ec7ff8e571c3a44d2718cfed238e2d3c3cb8f6d0ace38c47568bdf1712489c73d91131f7a4b8a5efcfed238e31d47b68fa31a7244d27decd4f18ea1c9454b90c71c6e360c24e8e410a86355c5cf8fbd1d2132166428bdf17ba36725a7cb4f226932165688bd917ae36725a7cb4f20ca3e2c8e391631c423db46ef8fed18ea2d948708e1d26d2487c8d685ed190a2d2c1b7909f16c62e5c6c58fa31b3e34e41e98ba90a66169c6dd8e41152e0e7480a87511c6e247c9b28e72a35b471c8b18fed26d2487c70e90e11eda38ec72b92e3235a2a5c6dd8e3724064d94720536996ca3db463a911317a236ec5a0920326d239fc7988fa2969f44d47f691c71eda389474d85ed1c76458c8708e1d1cae46b46dd8b412406390496f92e3152e2d3c71b8f7526ca444c73f8f3186de3cc28d6cfed238e31d47568e3126b234e49718ce91eea1c9433490c6a38f3fb48e38d3f1a7a46b46a091131b5644d28d6d0ed235a267c79951c79802471c5a88ddf1fda4b8c00687251d06452c88c86a514c9452e6f690af229629942328f3317f6444c6d59134a1e343c48768bef1e6544665a892e3001a4bd48cd911916fa2e047d192e3152e370c71b8939169e45cc89a8e1d1e7a395c9b28bd11b762d542c2887f1b992d46294843122e52d3e3928c3b15aa395c70e9134a38f2bbc57a91c7169e2d446ef8fed1c822fac6a09137180236cc6b490af18022d445a78e4117d644dc6a084651e664b8c00687251d062fec8a54d699ad23cfc8b9936122124b226d9cddf1bda1a9479f4bfba51e497279fc5c321e1377e7f68ddf1e7e2d445a78bfb1bbe3cfc8578fed1b66377c79f90af1c4a3a6c2f68e3b1fda36f489b8b3a9b6736cc8578e251d3617b471d8d790f2e) (ReplayFast.packedGroup 6 0x42e49a189911b3638440ff8e411f463db45778af519323c0c8f391c7231a36ec7f6913516ca31d46df911321723a6c2f68d9b1c22390458e81ff1f463db464c8f03194a387471d8e571e7a4d0c4c88b4515aa15bc88f90d319ba3ccc7518bb122553a8e8cd8ea2a3cf479c5568f33253643cc5d886a51bd9366e8e3918d226a3cf46dd8fed16ca31d46df9113268626445a290b91c3a3a6c2f68e3b1cae2d046cd8b63159a34ec29d8aad1c822b542b793649b7f2d0467b8121211206bc5c75343a26a3fb470e8e9b0bda38ec72b91c7231a36ec6a99343238e46347f68c75226a2d9479e8e07172636fc6c89157159a2ab26dfd1351e7a381c5c98dbf1fda387474d85ed1c76395c8e3918d18ea2d946dd8f6f1e8e479c2d381c71e66405c0eb8aad159a38440ff8e4123563dd494d90af14da2ec48088ec71bd9405e89a8fed18ea471c8c68e9b0bda387471d8e571e7a381c5c98f6f1e8e405c6a98dbb1d7e3d6c77e90d321a14d0e00390b926863a6c2f68f3d1d7e4c847938e40a6873d1c61d93429e4f438c79350b99b763fb45a08c75226a2d946c8915716c63d1c29d82f51c812ab689a8fed16ca479c7998dbb21da2ab48684f6f9aa63fb45b28dbb163a3cf461e8b87187619a46cf8f6f217239e42b790311d0e3d6c7e790d30e9a2b347088e409dfb3a6c2f6918d1e7a3d1c2d38d211dfa3c9c6cd8d8121c6329c3a68e409a431bcc9908d3b0dc234847444bb198062f241a08bb09b2b223c6ca4f7983fe2d9c5c74befa3a6386c71291c7226a3cf42328e491a8a26445c98e830e662fbc7bc8d831e7a26445c98d45226a34346e490b71b022e22686cd83226a39046868e411e7a26445c98dd5002a3a0c3998d45226a36ec8e3866913ba3fb48688c75218e480c94d91931cce2d045b28a6517aa33445978c4d16822ffc130923b1dda38ec29d92e50ea243a4633523b9cce2d045b28a6517aa334491d931d157a3eea597cb2f1dda4c0491d931d263637b27bccef91fda2d9463a8acd218e38447bc4befa3a63cf489a84651c9226445c98dd5002a2ffc6a28e251b76471c7478bef19fe3fb470e8b411cae42dc72090d10a76480c597929b1afa20641308bc90ea23c443758c6697df386c8e38de50bda3bb474d8cfe9ef312747204d0d9cae164468650b78e9a372267fccff18ea3fb267fcfed23a644d42328e491e7a33fc8cc9135183633a47418e070e66431c61d9157216d431e89a8c1b1a1233a45b28f3d1e8e3dd42d38eb11e8636445664e8f9c363cf489a8e3b0bda471c74d8ef91c4a3a3c8e98e9b1e7a30ec6a79157218e42dc85a87350ade3de46c489911fda39245a48cf308ca2fbc6874f799d3638948328f8b1e863de461a8fcd25ea44a4713915308ca45446ad9074a2a7454c8568e2515ce301c2e18c84a15b13a48a84e8f9e8e169c67f8e8f215a3fb45b28c1b19d234247ba929b1d623de49348acca15b31d47f64e8f9c3638ec2f68e9b238e3be467f8e2520ca3e2c53290ed22523dd474784e922a249ac69c8c751fd949ae70d91630b4e471c77c8e3b0bda36ec4c08b930e6a0eac74191b10e663fb486881ff262a49ac8c78f430662380c69090ac99ff474c71290651f1633fc6688d8913223fb47248b4916ca33cc2328bef188629948948c909ef3474c53284651c92221c6ad9074a2af44d46c8826d1fda39045a48b6518ea14ec5b14b899cae343666581ed1d5734347554c2da0e630b483b4f99974a2e9c7cc4c25984e3092707cf8b1c1e101471a8b329f672e0c8324e0f9f1641947078e25238e4632707ce0f1c6a101457791631f662e246d191571ef2325a8abc9e324713de67d98e0f1c6a101457791631712368c31e8f7915fa455c7c58fed03fe3c5c5bc92cf212d2e267078e35080a2e247078e35080a2bbc8b18e21187a367c7d98b23164235bc7f64b899712334489a4b899c1e38d42028fb315be45947f64d6f98ea1e5c5cb4b0799ea278c7254e0f96663e2a7d9cf8b1f66383c4f18c97160e36ec7bc8afd22ae3e2c57791631eda41947128d6f1712489c71e8c3b093a353c1368f6f032e15343ae856f1ab63d5a6b7ce211ade3e8c6cf84df00e246440ff8feca32346446cd886519622e7421f8f6a9963001c7f68b67259e3f248898ce9262a0cc46584fb3880a38d48328e251d3638ec2f64b339c7617b474d8e2520c932c60998cb09c1f3e2c5778e0f166638d42028f6d20ca389474d85ed1f66223c6f54fb39f4607fc7f64b339f1641947128e9b1c7617b2707cdbb25c22cf457e91571f164a348468c9719e641947128f331e4e2ffc14691791c1e0eac6ad8c8aa12f458c88990651c420cc47998d9f23fe4bd484b4f7995de3de4599840522c63db47208265221e3ecc5779163221e09945768adf1456485c7f98cdf19b23f1c7f64fb39b762cf47d94b339f1641947128e9b0bda38d471d4fb3a11a422c66d8cd902523e8c0708fb316663f227bccf8b1ef2463474d85ed1c7638d48e384049ef338948324b83970638926d6ce271bd9386e70d91d297072e0c74d5063a5be39728e9d1d314ca418c6d68f790d4a37b2604cabf1d3214a482b4f79a3a629948318f7901ba3f927bcd1d310323de46048d5f20c6359469f8dcb23c62f1c84c8bb719022a7c6248c511fc5372e8e987791ef2372c8ae509b8a86)))) (q (q (ReplayFast.packedGroup 6 0x324269acd191a8230046d78c0b1aa230e48e68735172634d292ed1d31c6a30048ad8e0f1c7617b492e8e9b1c92346469e90f7243e3e9c4c88e509f4f487c33b86031a7a3e9c7288e07233143de719905f1ca243dc71a8e3b0bda3a6c71290bd1802302c39a9221181231045b28c3d1d3245046dd8b41161948866239220a1ef356c616525da3a638d4600915b1c7617b492e8e3515e243246008e0f1c7617b46a08daf18de43dc61589911aa630a47648fe501ba4a7a614ce3515e243247078e3b0bda389c6f685c30d4a3242615caf1219230046a08e0f181630ac6fe8ec91fca03740ab8c90985738d457890c91c1e38ec2f68d411b5e389c6f686a50b86324292ece331d36392468c8d3d1b5e389c92e8e5d20be39446158c29257a2ea470e8e2916ca30046d78abf181600343928dc31d4e3c0c49c8f7717522d947758abf16960dbc5b18d7d172e490c8888d9f20ae34e42998fad1b76247c3a88e9e9eef37b47bb93591a7233a474c8c3b23993dde5d48fed180236ec5e48b41161a415c1a085851eee450c7a78f831aba3a7c1388d85103e1d4473282551e45311e6238c452399302655f8c0920ae2e1c218922099434c7c82b50bda1922bc483290bd1942373c7f391051909497669e8e331ca24664741800d25794a7e0ab8c9097f738d457890c91c1e38ec2f68e271bda1a942e18c909aa72d6c61150f79c1e43dc6a9899114f23a4470c4d5395e243246008d41181637f47648fe501ba055c6484c23984600327f2ce351c7617b46a98fe49bfb00346fe8e831726308a87bce3515e243246008d411c1e38ec2f68daf1c4e37b435285c3192137f661c8dfc9aa73a6c712515ba2b611945324f5b9aa63d6a8add15b1b12300487b91d31c6a30048ad8d891c7617b45fd8c411d36392469e8dfb1d064a7c719813f235d2fee71a8c0122b6362471d85ed17f60034741925d1e512fee8e992bd1d36392287bce351c7617b46f08c6f1d0649728add15b08ca299282fce33235d456e8e98e351c7617b48ad8e531d3639228add1d31c6a299471d85ed22b6417c87b515b9c6a474c5328e3b0bda36ec8ad8d9118823a6c7128e491a022fec718515b9c6a38ec2f68f2922b6186c69e8c01033641fc0068e831ab641da8adcde11d064b148ad8e9b1c494b7e8d792df1c252c1600692bca1ef300487b8e3523a638ec2f68e9b1c9134065a08ccf1c6646bc5b28b8f062a10048888d011a122c1456190be97f7066c69e8c0117f63c3a794ce3523a638ec2f68e9b1c91417e6c88c41235237b47138e9b1c4a39248328ed301ba3f9a87bcd3d0c3643dc6f08e831ab641da87bc61b1a7a30040cd907f001a3a0c6ad90769ca738d471d85ed1ca643dc71351f79bc247dc6374e319bc2456c8fbce832589456e71a8e3b0bda389c8fb915a97f7300400687251d062fea578ce3515e143268648e359c6a2ea67f684049a6b1c946a08d35175238c28bed04d1e4e4a32558c4a315613e8e8928d9521123e8c0d78f7895d745e47ccce6f1f312ac62139186a20b210c3a28c90995308248474dafa3621c946d751419a1245028e6cd17239a32a47ed4d559aaa4412793c9e3230d4636793918c9bcb379470d4af195e238ec2f64af195e23a6c7124af195e22ac4575917c9c1f383c82f50c9a1923ca2812c0b9204937d65b4861916c53fb67f691d31bea44d48e3918d1b7e31d45b48797234e2e5c5b181ff1f463db475890f121da33cc79951359bea3a6c2f68e3b1b7e44d479e91c716da46347f68c750f2e38745a48e5716c6364470881211c823c7c8894df59bea38948768f6d1d22474c6fa8e2520ca3e2c532912915da32447e88e1b1b7e3fa40e78b6d1c4a37d48768ead1eda299457491c71a3235144c88ec11fda31d470e90bf1a7233a47ba8fa31a9635bc59b8b4923321cd474191cd1a2e1ccc7af8ef91cae46c464984c7179a36e27e8c4e91c913b066fa8e2520ca3e2c532912915da32445748ec11c363f446c08dbf1fd2073c7128df521da458c53291c7088a2b7c70d8ae91bea38946df8d81213631e403284451fa235147f490ed22c6471c7218e1b05d63be47068fec9c87390c77c8e8f221e360c5894adfa30e2b7c5158cbb04ca2c0c7554cbb9c364c0c65d8e57221e3be2760ce410662055c63c4eab9df23aac72b4e439c6a395c72184ed1d81426e8328f8b14ca44a4576815719213f466fa8e2520ca3e2c532912915da3244574815f02ae31e26fad1d31c362ba48e38e2520ca36fc06e84651c9237d47f68c7516d23ac43cb91631eda3ab479e8fe91322387460d8d3919d23dd47468fa31ade356c59b8b491fa230b477c89811c821cd41d58e831c6a395c84d8d570e6619a46c58b9f216a42046c0893f227e35cc80850819ebe131c7218db906f23b2c8404ae99b7e444c85591349fcb419455a8fe71fca2ba485e8e5895db2bb4579917c9b7f44d47f68dbf1c4a4da470d91d31b7e38946dd8fed226a387463a8b65238e3cf45f790ed22c64344710931519a230f46cf8b1d1df2395c78f8c171c9213a46874cd1a3a636fc712913517de43b48b18dbb21a24c54532912920ca3e2c7f68b411c3a2d9479e8cd11e8e3dd46808c43192213a472489911a8a3c7c72b926aa6d3444c9b48dab21d936fe7f68c75226a2d948e38f3d1b76463458e8dbf2226) (q (ReplayFast.packedGroup 6 0x3c2e8ad85ed1d3639228afca651b22456c92e85ed1c36457c74d928f1c4a1cd49628d74a2bf36446dd925d22b6386c8c78bff174e2e942f6915f0e6a3f6c5ff915f1d0621ec1d58ed11a8a186c5328e0306ce0fb47858f671a3e24fc61089551ea12bae6ba8aeb258935d66dd86a51aea37b2832d25d22b641946f28fa71dda2e4c55f91b522b649746f28eed1d1a398c6c4899118c238845a48b690f2e2d8c5cb8aba9cc7351460390731d063754737887b002a398c70780dd02ae3242731cfe510da2efa8dace33236a362473151b59c663e9c7258e5c957f2e4c8ad925d20ca37947768fa70bda36ec5e48abf1c663a6c71291b513224a3c54f87351b3e36b463051b5a2b617b474d8e251b7646d4701918f25c2336c8929224957f2e4c5e48dbb22b649748328de51dda3e9c2f68abf22b637947768fa716ce3894806918d1b752d9e7d38b67132239425b3ce5d1f4e36ec6038b67209a3f944368ca30e6a3a0c6ea91b10e6600549698f5b262e38a470e8e1296cf3e9c6dd915b0bda4b848da8e02957f3a6c7128abf1b1239745b3904d1fca350c4368f790ea2394474f898120493de65e48dbb167a3de48888d95111e33ac6ff8e031af24c1255fd15b0bda3a6c7128abf24ba37947768cdb16ce3972725d15b0bda3a6c7128c071c963f946a1886d19463a0c6ea8e6f10f600545df4e4b969233d47938e4b160e4232940cceb250232a48c350739a8a301c6ad9072a22b301c6ad90729e4f23a47934bbf977e44547c84abb83fe2eaa746ce8d13223942746ce6d1d1a39447418aba9d1b383c6518fe501ba055c6484d9fa09a4c347f24dad9c422cf48ad85ed25c236b47018d9f051a3a3477f81ff251a3f9266dcdbb180e41347f2886d19461cd46ea91b1002a4b4c98b905696cf36ec59e8dad222207fc5b3908d2426336c8c38b391f9141368268f269727383c832936117b536b6094888f21154d863528c5b8b8632425edce0f22b617b46f68e2718b62f6a56cce0f22b617b456e8ad926c236b28c6d1b51ca246345c98ca11d0642828dacbff1a8a34648da873507563a0c76887331aa23f844108d2117ed35468d88d5118724c848e68d4b1fc52c761308c0717922e9c5d287351baa3f6c00a84bd1ee541968328b1d16c2419458e8ba7174a459c77c91590e6a3f6c8ac8dd5002a09848cf4b619c6604fc72e5167a2ce36245b0813f174a2e9c8b087351fb610fc74187331cde186c6a28b5b14ca49dc7c98f5b1c52332c71d86811c7e353c72e52779c6a1a9493b8dec97ef2fdc7f15167a2b617b474d8e48963b2c748b38f2e963b38cc8d74f2f9e5e419458e91469e5f38cc8d74cc3a4ba386c66186a51bd93d0e92e8e1b19861a946f64b1d974a2e9c6c491610e6a3f6c21f8e830e66186c6a28a651842144c8b78f5b1c52332c1d18e3b0d0238fc58e8d8922c23a0c3998f5b1c5229941d18ccb0d0238fc1d590091a8a30746a88f431e5e20248d78e8d22f23a8258ecd4f235d41968328b1d1b7649748b38e331cc6386a832ca6522b617b48328a65174e2e9492e8b6b174e2e945ea8fb323ee4b1439a900b1fb547de8ad85ed1d3639225ead15b0bda2f548fb925d0a2610fc532915b0bda3a6c70d8e490c364b148b78e070d4a37b45c1928b14ca331c56d92c51c0e3a0c399873517fe351c6a88c3914f23cbc74990671b020cc46b88e291c7e4c0c59e931f244a368c7d18d551b063e32981d30320ad4a2e70c8fa1018a489474f9125103e1d446ff4bd594ca38d43528ded01ba3f9a5b5cdbb16d62f5496287351d063f6c399928f1eb638a494586a51bda3ee48ff8b82a0cb3a6c7249065258a1cd484f8dbb20be4a2c9308e2919d2342474c4ef9a2b617b474d8e489cc739745b4879716922e5c5b18b0783fe44428b3cbc922ce351470b5167a2b617b474d8e48963b497458e916722b2375400a8ba5174e1cd47ed8261233d2c7670d905f1c66299472e8b6518362c746849110a2cf456c2f68e9b1c91427e30d8ba5174e419496287351fb639bc21f8f9324ba386c7198b3d20be39440628e9f1cba2d9440f8751213d41968ad85ed1d3638948328a651c1703747f38e0a99872cf48ad85ed1d3638948328cc31fce459c5838adb1cc644428ffca65176647fc1988e1297ab456c2f68e9b1c912dae5328e3501ba3f9c3528deca28f456c2f68e9b1c91402e5328955258a3a0c28987290c360eac21f900b0e6a4a3c3998d4716b63d6c7148e1d228e2dac72e8d4f9b463f846a78c331e853ece5328e350d4a37b493bc0dd1fcd4c0e1329302984338d461086a51bd93a6693b8e98a4bb4974707846509d2324284dc0dd213538d671a8fb2966738d45994b839c6a2e0c8b34e3b9c6a38ec2f68e9b1c4a2f548b386a51bd93ede71a8fb69f7338d47dc4e1b9c6a3be470d4fed9fda2e64900517fa2fe474a86cd0c921b138a65d48e289f0f43245788f869cd32bc4734515b9c6a38ea724ce4923a53a7e5d48e9e992343245788c909c07380c70d4fb1a1922bc47d84e059c0a386a87bcaf12192210c87b4fa79c6a474c71d85ed1d36392292ed25d1f4e49748ad8d411882487c09f91ae9a8338d46a08d891802383c71d85ed1b5e31bc5fd8af1219230046a08c0b1bfa3b247f280dd253d2fee6008d411b5e2fea7d3ce3320be04fc72e50f78e8a) (ReplayFast.packedGroup 6 0x461c7f292311dfe2eac14685a11c05301e92e8c0702423972603ccc315ba4d8472e915b0bda3a6c7128c071b762d248468fe51a8621b47378d8922292b766618a651b762b746679165244a386460e8c6095b300b40d88baaa6c3383c9b08cc31b762b645328ccf22ca489470c8c1d18c14d869b08bdaa2cb36ec8b290d91f81330e6618b5924ba3c348be8121005a2eac72e517d980e456c2f6918f1c063a6c69b828d1c4a45f48ac8fe49987330c5ac507784c2301c8ad85ed231e380c69b81a71e0241dc25e8f989987098492e8f0d0c3620645e48cc3024200b45d58e5c9987456c2f6918f1c0634dc7804b599c1e2d646618bda96b3497459e8cf716b2447492e8f0d005a2eac8d7511d962244725acd25d1e1a2d64532925d22b617b40908c5b231e37b47138e9b1c0645e47128d7496b32bac0168bab1cb92bae532915b0bda463c74d8e031c4a2baa571d25d22b617b45718e9b1c49447692e911d16b246bc6c78fb0a0cb4194582925d215636ea582d0651f4e386c5828e351ff2364492e8d0522b617b48318bc924ba3414707915b0bda245c8a68b6516822e3c5b187511d3e02e460d83d719223d940ab8cf11fca38144369254a0c7418c41686751eca33c467e8e031fca21b487c4ff99c6a2f6c7078ff8a0c7418c91290569c6b299406e8a6522b617b474d8e351c4a1a945684b0596b62c1469e90eb001a3a0c6114b05960a2f6c7078ff897572eac7104ff98b861a946484b059a7a30145828e831ab63fe2832d0651bca3bb470d8de11d06347a776d15b0bda3a6c7244de59f4e456c6f28eed1b763b4c8d48bdb1a7a300468c8ca31c1e03740ab8c9099473f944368ca31cde43fc7488dcf1792302c6008c39184e30948e68f0f153e29c47b94e91985a3a4470c4ed39c1e456c6f28eed1da63b247f280dd02ae3242769cdbb24ba2f6c7698c1d18c236ec5ed828924ba2da45a58a15172e2d8c37f8fc29da73864769828916d22d2c50a8b9725c62d8a769d2251c31328e69e8ca2a353364492e91a91da649746c891a91ca53b4e9128e189ca7307463051a9942a46a26f0cde114ca38d47298ed31c15347e71a8d1ea0cb41947d3915b1bca3bb46e38e191c1e34f46028c5b17b62f249868c5b17b634f46028e91130203747f2886d1cde3bfa986cc9102ae3f944368e6f261a30b47f04ec99a7a3014764886d001a2a5c6e18f03196a2efa661c5c30d4a32427f0cfe1153d371e8ad8de51dda30e47078c5b17b62f246e38fe501ba055c6484dc79a7a301468c886d1b8e39bc9864c5b9c1e1a9462d4c239a7a30146118d5b1859347e7298d1ea0cb456c2f68e9b1c3638d47128e4914ca03743528ad19ca637b45688ed31fcd4976707925d08ca13a46484fc396b244747e1525da4ba41946618fa7245a48d48ad8de51dda3644725915b0bda3a6c7128de51dda41cc6a28c071b222cf48be8fe510da39bc9af8c2d17263182839cc071a8a456c6f28eed20e61cd470383ab1da2388c6c89315169233d47f2886d1cdd392e7198d891c96397291ace0f19864d845ed4ca390da39bc6514d899b1239745a4923499eb35148ad85ed1d3638946c88cf51e4e423c6b68bc322b617b474d8e251e4e0a344c08e03250238a494790671fc12f0e5e18fd9179a307c8628e030412461c91c8da31cb94c568ad85ed1d363894603908d1fca21b4737508d99ea3c9c8465073a2b617b474d8e2520e6264484d8fe51dfe0a347018ceb262a2d2463053159b222e4c588908d1cba48948c38265262a415a916d15b24ba330c6f28eed1f4e41946c885ed1b762cf48c7922d22b637947768d451e1636446dd8b3d22b617b474d8e251562484c845918713122b5c5438c7e9e173c2c5ed522d9d3638947018d371e162f6c5589213211a422c8c3813902522b5c9169111172a3c928acceff10da39be7418dd51cde21ec00a8bbe9e1736446dd918f17fe456c2f68e9b1c063894146917d1fca3bfc4368e831baa39bc43d8015177d330e8328cc31e164564603925d1ea2386c7198b3314ca2b746678d910c362064736910701ba32345d98ca123de1cb47118b1f1cb9330e8328d9124ba456c2f68dbb1986457c5e48e1b231e380c69b8e16a2bf36ec5328d9122be38cc5d38d891a0239725d3d15f22b617b46c88dbb24ba386c8c78e031a6e2ffc5328ba7174a37ec39a8fdb22f23d0a661d15b0bda3a6c7245159a4ba3d4470d8e331666299456e8ccf174e2e946c88bff0c36456430d925d1ea2386c5328ba7174a36448ad85ed231e330c7018d4312aa4b14365873507563a0c7ed8ed1201221ec21f836722de3b947b38c4b186642928acd1590e6a0eac7ed8e23087e2c7c72e523596d21e5c5b14b1f96922da48b28797163e48d46c5842ca2b329949628e0a9ea33d4458e91589ea3386c5328e351a8a2b746678ba7174a36448ad85ed17fe186c68f873507563a0c7ed8ed11c4621ec21f8f51262a2afc4aa85131842380c675918f2112489482b8bb3170637b45a3851d21192afe5328e351c152e4e5b48d890f2e2d8a7a8cba5174e35145328e351a3e1cd47ed843f1d0621ec1d58e231da2186c5ff8add199e36448ad85ed1ea225542898c211c0633ac8c790891cb93d465328e351c1542265a4916521122c7c6b6826a98430d9c7b3893f1dc9347e53292c51c15))) (q (ReplayFast.packedGroup 5 0x2ed65da917f1952380a673d25d04c2186c40c8bc71e0234f46738d4515b22c42650d25d1a7a098430d92911942111472e8e1116922da45b18d2d235d3f9e7f38fa717b22bf45ff8c7316663edc7c590f715692ffe5ec8bd715fa34f492e915b0bda2ffc68b873518e62ccc74d8f8b1c4a43948c391a31c060a346ad8c8a9f2b456c7ca91869f6f2f5c7db8e690bda47747c550b1a4ba34448584fe7a4ba2bf469e8fe722b617b474d8e49258a3a0c43d92490c362ffc98489551a8638946dd8df51c662d1c5a48ded21e63ffc9129057088a3fb4175917116261a9c5d54e33a4ba2bf469e915b0bda3a6c7f38e49258a3a0c43d861b17fe4c244aa8e251a2238cc6f690f31ffe2c4467592151c0537d669e8df5169239726fad25d1fce3924924861b17fe4c246508dbb1ffe39746fa813f235d38ce3528a6495b32b64719524995fa3f9c532915b0bda3a6c7128e49249249749628e8310f62ffc30d930912aa2cf2924d0f30d4a37b27ffcfff1a792cf692e8d3d11fe2cf4688915b0bda492467592151c05492669e8b11249238ba7f3ca6522b617b48ee8fe701ba29927f3cfe70d4a37b269ed25d1a7a32fc70d919b0c52003443d8d5b225d386e70d90ff133e325a87fcd3d21fe32447f289251c353e1e3df89251f0d43fe57e8d3d1c36456c2f691dd14522ad269ece1b08ca299270dce1b1f4e32fc92e8d3d1a2e1cd45ff90ff1ab630b287fcbd717b2497487f8f911f9a35247d08b5b1a36497469e919b001a2dfc53c8fa50c0634d268dcd1b20fe394c6c88797142a37fc96f8e50a0ff49745ff8d3d1a2e1cd48cd800d20fe356c2268ba2a5bf4b7c33a925f1e122e6c5d54cbfa4ba3ee465f50ff97ae2f6492e8dbb17fe345c39a8f911f9a34f487f8d491ab630b270dce1b180a49745328e9722b617b48ee8e5501ba3f9c3528dec9a3738cc7284c05a2b617b474d8e48a1ff497468b87350c3e356c87f4d49a4ba35245e58c051a363e8257ecafd24b92f5e5eb925c9a93352492e4bd997b2497692e8e0f20ca13a4648506588ca497692e906517922b640908e5c97932f2456e8ae3180e4974832917d215636ea5e4d25d20ca2f240908ad91cb92f265718add180e419492e8bc920ee42ac6dd4ae3a0ca4974571906517b6301c92e90ab15d52b8e0908ad91cb92f6e5718bda95d72b748328aeb1b752b768ad85ed1d363922603d065180e456c2f68e9b1c91301e92e8c0715b22b749b08cc3211a2d249128e19183a3182846d15b0bda3a6c712908d262a350c7f24cc3980e330c56e93611b7633dc5a492251c3230746304cf7a2b617b474d8e2524ba33dc7268b11211a) (q (ReplayFast.packedGroup 3 0x3e9e2328fe695fb3e9c57e4fe59f4e3f925ebcbd7216134f669e8cf316862c4264acc951a2e2a7a5ebcfa717ae2f6481b4d179f4e345c92e4fa79fce11945324b439fce2d0c69e4cf39fce33cc69e4fe79fce3e9c7f3915b0bda466c92e915b0bda3f9c99f8e9b1c91466e8cd925d1a7a098430d915b0bda20645e38ca11b764a447ff918f1c0634dc780519b9d3639227d3cfa723363f948ad85ed1d36389484d4afd95fa3e528cdd25d1a2e1cd48cd887b0c52350c77f886d051a44c2650d25d15fa34f4532915b0bda3a6c71282610c3632849488fff01ba449c6738b49244a415c1758bb524ba2f1c6ea80151c6d) (ReplayFast.packedGroup 1 0x57e8d3d1ffe3e9c6018c951796497264ac3411ab632527d3cfa715fa34f47f28f871fcd3f967f28bd71ffd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000002100040080050000000000000440000002040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000002100040080050000000000000440000002040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b36 : plus l z d 36 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 36 = true ↔ _s 35 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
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
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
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
  have b100 : plus l z d 100 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ _s 35 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  exact peel_all [9,34,58,66,73,102,106,160,162,175,186,200,205,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b36,b51,b53,b80,b81,b87,b93,b100,b102,b117,b120,b121]) rfl
