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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4292961)) (leaf 68727329169461)) (.fork (.fork (leaf 136901614280873) (leaf 47380054034)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 1138976170440675999679115264076)) (leaf 4588001)) (.fork (leaf 56187573) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 140204578824415)) (leaf 464718308107)) (.fork (leaf 4210971) (leaf 57730333745161))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4325653)) (leaf 4325755)) (.fork (leaf 58399683) (leaf 56335047))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 54712833)) (leaf 68726792233005)) (.fork (.fork (leaf 4374801) (leaf 7129)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 4555241)) (leaf 105015105904687)) (.fork (leaf 4358441) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 4588003)) (leaf 45501833335)) (.fork (leaf 4440475) (leaf 4440517))) (.fork (.fork (.fork (leaf 4440523) (leaf 106115557138605)) (leaf 1084509830362490931463398277174)) (.fork (leaf 841863304062539150880236142612) (leaf 132506252353681))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(monoC true 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 1084492905179650891422031331382)) (leaf 103915460059181)) (.fork (.fork (leaf 140202833862871) (leaf 4292941)) (leaf 4506063))) (.fork (.fork (.fork (leaf 673) (leaf 4440571)) (leaf 822024830477183337389646970892)) (.fork (leaf 31339638497305) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 466060649233)) (leaf 53332690001951)) (.fork (leaf 4276505) (leaf 53746059))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4440501)) (leaf 56138415)) (.fork (leaf 101716972740661) (leaf 4538829))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 1025081454921766890906921844766)) (leaf 136905372803303)) (.fork (.fork (leaf 47834058006599) (leaf 109410601984131)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 4227393) (leaf 136904835915945)) (leaf 52231030431771)) (.fork (leaf 121509793800269) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 45099130993)) (leaf 35737953542169)) (.fork (leaf 50601672770) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 4292987) (leaf 643)) (leaf 46440415236)) (.fork (leaf 871577492225609516479488393248) (leaf 123709890863261))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 846815668756404478836625522758)) (leaf 56531679)) (.fork (.fork (leaf 69827243728991) (leaf 141304224768237)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 87421577420827)) (leaf 51944013910)) (.fork (leaf 53332690018391) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 30239321546759)) (leaf 128104447402121)) (.fork (leaf 70927023349823) (leaf 4522493))) (.fork (.fork (.fork (leaf 4325659) (leaf 1049843277800703140339202981928)) (leaf 91819355463811)) (.fork (leaf 132506789388457) (leaf 4260121))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 135805324288227)) (leaf 53331750395977)) (.fork (.fork (leaf 4276601) (leaf 33538661785629)) (leaf 55024167))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 53331750395921)) (leaf 4456927)) (.fork (leaf 70927023825015) (leaf 4505999)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4440477)) (leaf 4555181)) (.fork (leaf 1247920940039705221736103870584) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4424185) (leaf 58039191)) (leaf 40133315338247)) (.fork (leaf 101716973494325) (leaf 124808731320451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 132504104607917)) (leaf 4571527)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 56515293)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 130306155323469)) (leaf 461765157637)) (.fork (leaf 136904298930329) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 1049828770395719859609753681960)) (leaf 57088803)) (.fork (leaf 136905641205941) (leaf 4276579))) (.fork (.fork (.fork (leaf 43756789853) (leaf 1064700371882249584611597336622)) (leaf 140204444672231)) (.fork (leaf 55073325) (leaf 4505987))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 1188499817268455151218130681952)) (leaf 68725718556749)) (.fork (.fork (leaf 53330676293661) (leaf 841863304062557166928214392852)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 99509359386645)) (leaf 95111044505643)) (.fork (leaf 18143888236565) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4489645)) (leaf 4456961)) (.fork (leaf 4571549) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 40132468775) (leaf 99509896421429)) (leaf 4407803)) (.fork (leaf 52883652708) (leaf 48933972287513))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 54155709)) (leaf 80823433846787)) (.fork (.fork (leaf 44535523156041) (leaf 737863646672391243276268879882)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 67626072694811)) (leaf 4522491)) (.fork (leaf 44535523123217) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 101717107974297)) (leaf 4210987)) (.fork (leaf 461496689413) (leaf 681))) (.fork (.fork (.fork (leaf 57285435) (leaf 990414902064898750246649167888)) (leaf 452368769771)) (.fork (leaf 140204578824383) (leaf 125906229502117))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 72019286777859)) (leaf 96217938911367)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 136904835899561)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 53598585) (leaf 140200686117047)) (leaf 136905372803301)) (.fork (leaf 136905641238745) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 139103322218709)) (leaf 1143928535060736335292688089166)) (.fork (leaf 127008828317795) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 48453926946) (leaf 443777786579)) (leaf 53582199)) (.fork (leaf 4555201) (leaf 226))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 53614971)) (leaf 55401045)) (.fork (.fork (leaf 4424177) (leaf 99517815234611)) (leaf 4342019))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 767577834835439091427274276902)) (leaf 752720740753933180650568089616)) (.fork (leaf 22541129293829) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 55531042054213)) (leaf 52822711)) (.fork (leaf 647) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 53025075)) (leaf 671)) (.fork (leaf 30238247673863) (leaf 4440499))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 136904298930391)) (leaf 29140078370853)) (.fork (.fork (leaf 623) (leaf 55531042086981)) (leaf 4473223))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 30239724216359)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4506031) (leaf 4555189)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 1143928535577249675704961974350)) (leaf 4530727)) (.fork (leaf 53332689936415) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 69827109511223)) (leaf 4301323)) (.fork (leaf 473846227747) (leaf 112706183602245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32, 8, 56, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 945862961526514563876414799934)) (leaf 54532587)) (.fork (.fork (leaf 55614063) (leaf 118207768879239)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4325753)) (leaf 629)) (.fork (leaf 66527500738601) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 762606125262424593148619816980)) (leaf 70926889607285)) (.fork (leaf 100617059377319) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 97318389293101)) (leaf 96218475782191)) (.fork (leaf 112711552868493) (leaf 4473271))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 92919001391241)) (leaf 141304358985975)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 103916265447477)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 4292893) (leaf 96211495673871)) (leaf 53332689952847)) (.fork (leaf 118208171548823) (leaf 1044890913106860332580175134758)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 4522495)) (leaf 4407783)) (.fork (leaf 140204578660475) (leaf 4227345))) (.fork (.fork (.fork (leaf 4571561) (leaf 118211393151111)) (leaf 87421577486363)) (.fork (leaf 4432411) (leaf 452637237995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 29139004497941)) (leaf 39033266823171)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4407695)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 62126769446957)) (leaf 445254361817)) (.fork (leaf 464449839883) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 95110776004621)) (leaf 123710025179351)) (.fork (leaf 1168683104938148213610415063128) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 86322064891931)) (leaf 4473301)) (.fork (leaf 4424105) (leaf 683387635040034771392100712452))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 4456951)) (leaf 4497955)) (.fork (leaf 141304224751841) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 55450203) (leaf 4407755)) (leaf 250)) (.fork (leaf 1188499817268455153417153937504) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 55630449)) (leaf 45631544647683)) (.fork (leaf 141304358969569) (leaf 55990941))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 464584073995)) (leaf 55433817)) (.fork (leaf 135801968320663) (leaf 70926084087873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 34638307647519)) (leaf 106114751783085)) (.fork (.fork (leaf 44964896879) (leaf 125909316690019)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 452503003883) (leaf 22541666164743)) (leaf 58384685)) (.fork (leaf 443643552467) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 16084238292916330507)) (leaf 4391267)) (.fork (leaf 4473321) (leaf 460288582399))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 64328745918563)) (leaf 4555235)) (.fork (leaf 96218744217647) (leaf 54319569))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 132506252353741)) (leaf 139100905971885)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 70926889590881)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 461630923525)) (leaf 70927023743073)) (.fork (leaf 137997098901619) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 53332690001999)) (leaf 87420906365063)) (.fork (leaf 99515801968661) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 4538779) (leaf 46173003905)) (leaf 31339772813337)) (.fork (leaf 4243835) (leaf 1247918824308831417896466317432))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 42951385169)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 4227361) (leaf 4571567)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 42334217674757)) (leaf 4456879)) (.fork (leaf 123709890896077) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 1109252612881106658073752371264)) (leaf 139103322218701)) (.fork (leaf 4473239) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 476933612333) (leaf 5021876)) (leaf 136901614280857)) (.fork (leaf 4210975) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 141303956250849)) (leaf 645)) (.fork (.fork (leaf 453979579121) (leaf 4489665)) (leaf 5021748))) (.fork (.fork (.fork (leaf 54696447) (leaf 649)) (leaf 56892171)) (.fork (leaf 1228113899115946189564484649072) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 123710025179345)) (leaf 439079592649)) (.fork (leaf 14844279480323) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 4391269) (leaf 53762445)) (leaf 4522465)) (.fork (leaf 35738356211759) (leaf 432904823479))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 96210421899279)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 135805190037703) (leaf 70927023824991)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 467537224469) (leaf 4538849)) (leaf 87421443301511)) (.fork (leaf 4211071) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 99517816152117)) (leaf 98)) (.fork (leaf 44535388905489) (leaf 4235779))) (.fork (.fork (.fork (leaf 4456857) (leaf 72018481422339)) (leaf 112707257376845)) (.fork (leaf 655) (leaf 54628696190))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 42280214599)) (leaf 58186665)) (.fork (.fork (leaf 58384665) (leaf 473711993635)) (leaf 58384727))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 58219437)) (leaf 53942691)) (.fork (leaf 52212482138) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 131403384938543)) (leaf 4587989)) (.fork (leaf 58384725) (leaf 4571545))) (.fork (.fork (.fork (leaf 58384741) (leaf 4555261)) (leaf 67626341195803)) (.fork (leaf 121506572230797) (leaf 128108474425541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(endC h 11 true (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4342045)) (leaf 35736342732817)) (.fork (.fork (leaf 123709622493337) (leaf 1105924)) (leaf 55827081))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 469148033815)) (leaf 1188499817268446144018875940960)) (.fork (leaf 4374813) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 841863304062557166928214507588)) (leaf 66526426865737)) (.fork (leaf 40133852274697) (leaf 4358465))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 141304358904033)) (leaf 74225826193411)) (.fork (leaf 935920755438411884356153589818) (leaf 140203907735759))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 931005867666333557035696324664)) (leaf 99509627953173)) (.fork (.fork (leaf 469013799703) (leaf 4473257)) (leaf 1064700371882245078263190896686))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4563499)) (leaf 4456953)) (.fork (leaf 4538777) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4522453)) (leaf 4292939)) (.fork (leaf 131403384741935) (leaf 135804653068439))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 140203907735783)) (leaf 4268551)) (.fork (leaf 100615985488007) (leaf 26941189365801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 136905775440055)) (leaf 132507057627309)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 836910939368709853920291733522)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 107212249784323)) (leaf 4358525)) (.fork (leaf 58022805) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 95118293082253)) (leaf 48934106603603)) (.fork (leaf 124802288099427) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 137996964618331)) (leaf 599)) (.fork (leaf 85214097530891) (leaf 96218744414351))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 1158785629216065251710269030484)) (leaf 4309287)) (.fork (.fork (leaf 54663675) (leaf 871577492225609516479219892256)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 4506097) (leaf 445120127705)) (leaf 101717107974313)) (.fork (leaf 4588027) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 52642485)) (leaf 136905775440087)) (.fork (leaf 4292907) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 53331750412305)) (leaf 4456945)) (.fork (leaf 4473315) (leaf 4473299))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4555249)) (leaf 615)) (.fork (.fork (leaf 132503030849709) (leaf 132507057823917)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 53221707)) (leaf 66527500640329)) (.fork (leaf 53332555767837) (leaf 437737251523)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 451026428647)) (leaf 121509793849421)) (.fork (leaf 55528894341157) (leaf 56711925))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 112707257475149)) (leaf 727958917284696619459446849542)) (.fork (leaf 48856629288) (leaf 38521659407))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 4522393)) (leaf 57645927)) (.fork (.fork (leaf 92918464454791) (leaf 4456849)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 40134926082057)) (leaf 990414901474535384244131266576)) (.fork (leaf 123709622509721) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 57990033)) (leaf 106114751766673)) (.fork (leaf 53008689) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4538769) (leaf 22541666164741)) (leaf 72018749874179)) (.fork (leaf 4424149) (leaf 467671458581))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 455858856691)) (leaf 141303956300021)) (.fork (.fork (leaf 42682916941) (leaf 713101823203226734181224775704)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 460020114175) (leaf 58384671)) (leaf 53330676293649)) (.fork (leaf 4473319) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 78624276406403)) (leaf 98416693764227)) (.fork (leaf 131403384971431) (leaf 43085619283))) (.fork (.fork (.fork (leaf 54352341) (leaf 117110136348821)) (leaf 70926889394241)) (.fork (leaf 99517816021045) (leaf 440556167885))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 67627683438643)) (leaf 127008023044231)) (.fork (.fork (leaf 4243837) (leaf 4227381)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 1124114240803434059977488121926)) (leaf 99513654485013)) (.fork (leaf 631) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 70926621089889)) (leaf 1084509830362490931464203714614)) (.fork (leaf 4522451) (leaf 133))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 4260167)) (leaf 14844816416771)) (.fork (leaf 85214231748619) (leaf 69825498701903))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4292929)) (leaf 141304358772929)) (.fork (.fork (leaf 120407060602907) (leaf 931005867666333557036501762104)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 455724622579) (leaf 16084304263614980227)) (leaf 4407799)) (.fork (leaf 4522431) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 124807791796355)) (leaf 56171187)) (.fork (leaf 34636696870935) (leaf 58384695))) (.fork (.fork (.fork (leaf 4571523) (leaf 1010224360840251973481320742936)) (leaf 135805190037671)) (.fork (leaf 130) (leaf 47782756376))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 478275953455)) (leaf 132507192058031)) (.fork (leaf 123709622509781) (leaf 4456919))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4522395)) (leaf 95115071070253)) (.fork (leaf 931005867408065628105368862776) (leaf 901291679798411096616602468428)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 140202833862863)) (leaf 46843117578)) (.fork (leaf 4407767) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 4456959) (leaf 4571583)) (leaf 41877512257)) (.fork (leaf 35737953558581) (leaf 1208304440340565946931072008296))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 679)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4374849)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 4489713)) (leaf 4276521)) (.fork (leaf 45636067449) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 85214097530899)) (leaf 46732801122309)) (.fork (leaf 4227437) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 1109271653573455062323789299776)) (leaf 4596271)) (.fork (leaf 11545476112387) (leaf 5014111))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 4309289)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 1262776220732490710621275799678)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4424089)) (leaf 140204578889919)) (.fork (leaf 123709085556881) (leaf 51129237069837)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 85222151577731)) (leaf 69823350956063)) (.fork (leaf 464852542219) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 4366867)) (leaf 5218380)) (.fork (leaf 140204713140347) (leaf 4211027))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 70925010329689)) (leaf 134705007239381)) (.fork (.fork (leaf 53565813) (leaf 1228113899115955198962762645616)) (leaf 1242968575382764907674482425974))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 454113813233)) (leaf 469282267927)) (.fork (leaf 439213826761) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 47830836387863)) (leaf 40669405231)) (.fork (leaf 132506789404841) (leaf 4424141))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 69825364418639)) (leaf 26939175854089)) (.fork (leaf 4522457) (leaf 66528440148023))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 70926620958809)) (leaf 4407703)) (.fork (.fork (leaf 4473317) (leaf 56924943)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4563499) (leaf 4571575)) (leaf 4571547)) (.fork (leaf 68727597867061) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 35738356146207)) (leaf 140202833862815)) (.fork (leaf 99516339658901) (leaf 54483429))) (.fork (.fork (.fork (leaf 4571585) (leaf 66524279119897)) (leaf 792339655980340863884071403552)) (.fork (leaf 665) (leaf 4407687))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4465183)) (leaf 80814775779332)) (.fork (.fork (leaf 53017886822) (leaf 1158785629363652716749034913876)) (leaf 4243739))) (.fork (.fork (.fork (leaf 4489629) (leaf 46574649350)) (leaf 131407277777123)) (.fork (leaf 4489725) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 65425170161703) (leaf 57809787)) (leaf 58384717)) (.fork (leaf 444985893593) (leaf 122610110881943))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 58384737)) (leaf 18144022437905)) (.fork (leaf 136901614297269) (leaf 66527500509225))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 100615985504407)) (leaf 99517413531813)) (.fork (.fork (leaf 136905775554777) (leaf 53975463)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 127005338443943)) (leaf 111610833232003)) (.fork (leaf 4424133) (leaf 132506252353743)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 57072417)) (leaf 4440573)) (.fork (leaf 1049843277800734667185862017064) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4268551)) (leaf 106114751766697)) (.fork (leaf 138003407855771) (leaf 50467438656))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(endC h 37 true (by decide))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4407683)) (leaf 434515632827)) (.fork (.fork (leaf 4325683) (leaf 4260113)) (leaf 4522391))) (.fork (.fork (.fork (leaf 4424189) (leaf 67627817787491)) (leaf 140200686117039)) (.fork (leaf 4432411) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 26)) (leaf 105015105675311)) (.fork (leaf 57662313) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4407775) (leaf 53332287234073)) (leaf 473980461859)) (.fork (leaf 141303419248849) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 123709085573325)) (leaf 569)) (.fork (.fork (leaf 105014032031895) (leaf 4555257)) (leaf 8246941245443))) (.fork (.fork (.fork (leaf 4325757) (leaf 141303956119769)) (leaf 4391251)) (.fork (leaf 4260169) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 1257824460501553204927940493436)) (leaf 955748349207967563039883952259)) (.fork (leaf 57105189) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 4465183)) (leaf 4309293)) (.fork (leaf 807196751205662006868798095366) (leaf 141304358969585))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 1143923699357457876775989264462)) (leaf 51129237069845)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 137997098901595)) (leaf 57269049))) (.fork (.fork (.fork (leaf 601) (leaf 4374835)) (leaf 1158785629363639204299945443412)) (.fork (leaf 136905775308983) (leaf 18143619719177)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 43891023967)) (leaf 137997233119347)) (.fork (leaf 106115691372719) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 4407727) (leaf 55040553)) (leaf 103915996749877)) (.fork (leaf 70927023611969) (leaf 476665144109))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 4555259)) (leaf 54303183)) (.fork (.fork (leaf 4489697) (leaf 106115288703129)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 2163392811492445440261135065858036871672676356)) (leaf 55958169)) (.fork (leaf 58384693) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 109411541508227)) (leaf 53331750412361)) (.fork (leaf 990414902064898750246514917392) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 123710025113807)) (leaf 1138976170883411369896696709196)) (.fork (leaf 55530505150469) (leaf 4243797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 1138976170883411369896697168012)) (leaf 24740152582149)) (.fork (.fork (leaf 22541129293831) (leaf 51129505521691)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 92919001325703)) (leaf 4342043)) (.fork (leaf 132503030833297) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 990405230067978467210733617168)) (leaf 35736342749201)) (.fork (leaf 53795217) (leaf 4440451))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 35736342732825)) (leaf 69823350956087)) (.fork (leaf 4424129) (leaf 51132995575837))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4374811)) (leaf 4506061)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 4407779)) (leaf 53002939))) (.fork (.fork (.fork (leaf 58384681) (leaf 139104664461493)) (leaf 42336097181701)) (.fork (leaf 141303956250817) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 140204444672215)) (leaf 40134925950983)) (.fork (leaf 139103322218653) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4506083) (leaf 57629541)) (leaf 58384669)) (.fork (leaf 1059748007188411278803332268172) (leaf 4538781))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(endC h 13 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 66527500738633)) (leaf 831958574674898568059919368208)) (.fork (.fork (leaf 17043571204103) (leaf 437468783299)) (leaf 5218911))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 141303956299993)) (leaf 436126442177)) (.fork (leaf 53823291506) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4473305)) (leaf 124808194449539)) (.fork (leaf 58203051) (leaf 55777923))) (.fork (.fork (.fork (leaf 4325695) (leaf 68727732084829)) (leaf 53332287332425)) (.fork (leaf 53959077) (leaf 43354087511))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 53385567)) (leaf 4227353)) (.fork (.fork (leaf 4292909) (leaf 585)) (leaf 68727732084845))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 70927023808609)) (leaf 134705544077493)) (.fork (leaf 95117218521101) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 1163730740281207899548793618518)) (leaf 43432789811215)) (.fork (leaf 95115071037453) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 66528037642313)) (leaf 463241732871)) (.fork (leaf 70926889525345) (leaf 134702322327605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4211043)) (leaf 66526426767385)) (.fork (.fork (leaf 130307497500845) (leaf 54499815)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 136903762043093)) (leaf 931005867666333555936184696888)) (.fork (leaf 29138736029701) (leaf 13745036271623)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4358523)) (leaf 70926620958785)) (.fork (leaf 4530727) (leaf 4506023))) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (leaf 68726792429613)) (leaf 69827243728959)) (.fork (leaf 58384761) (leaf 59930430972003))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 127004935774343)) (leaf 52229017165851)) (.fork (leaf 62125695672361) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 112706183602251)) (leaf 841863303177095435342177665044)) (.fork (leaf 132505178595533) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 66524279136309)) (leaf 4407743)) (.fork (leaf 35737416622125) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 57056031) (leaf 29139004465157)) (leaf 24740957888517)) (.fork (leaf 635) (leaf 85218258280459))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 96216999387271)) (leaf 4243763)) (.fork (.fork (leaf 35738356211743) (leaf 54843921)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 97318390276241)) (leaf 130304007577645)) (.fork (leaf 1143928535577249675705230868558) (leaf 4260175)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 55974555)) (leaf 54876693)) (.fork (leaf 1010214688548219814063071363096) (leaf 4342113))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 46734412161093)) (leaf 4571537)) (.fork (leaf 53332287348809) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 137997233135739)) (leaf 5014110)) (.fork (.fork (leaf 7194383321030331514884) (leaf 85218258296859)) (leaf 4538755))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 673482905652448238364382052364)) (leaf 85214231765019)) (.fork (leaf 4309329) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 40266702889)) (leaf 443509318355)) (.fork (leaf 48051224604) (leaf 53401953))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 113810124972175)) (leaf 123710025162911)) (.fork (leaf 47830836371463) (leaf 58384719))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 66524816023605)) (leaf 4424165)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 141303419248833)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 54139323) (leaf 625)) (leaf 141304224555201)) (.fork (leaf 4588017) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 881482221023039860632889884708)) (leaf 965653078595662189055595044870)) (.fork (leaf 4522423) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 121510330736797)) (leaf 871577492225609516479488393296)) (.fork (leaf 56908557) (leaf 139104933028021))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4260145)) (leaf 53778831)) (.fork (.fork (leaf 42334217707533) (leaf 4276581)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 4260137) (leaf 85221748859011)) (leaf 30238650343447)) (.fork (leaf 4407711) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 443375084243)) (leaf 1138976170883411369896697167948)) (.fork (leaf 1079557465668652625655670014100) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 49796268086) (leaf 4440525)) (leaf 54680061)) (.fork (leaf 4260215) (leaf 53328528793617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 23 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 122610110881991)) (leaf 4424161)) (.fork (.fork (leaf 118208171532423) (leaf 135805726941411)) (leaf 56351433))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 4227369)) (leaf 454248047345)) (.fork (leaf 693292364427837485998026178580) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 39058595863)) (leaf 4440531)) (.fork (leaf 1242966761957119472988094644342) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 56367819) (leaf 97318390292525)) (leaf 4424093)) (.fork (leaf 4522463) (leaf 55810695))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4440541)) (leaf 105015105904807)) (.fork (.fork (leaf 130303739125805) (leaf 44535120011273)) (leaf 172))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 53332287348821)) (leaf 926053502972486242928262037558)) (.fork (leaf 128108608643271) (leaf 136905775554793)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 66526963769429)) (leaf 69827243532351)) (.fork (leaf 44) (leaf 56498907))) (.fork (.fork (.fork (leaf 122) (leaf 135804250415303)) (leaf 139104127393965)) (.fork (leaf 105015105871919) (leaf 116008879808643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 56695539)) (leaf 114912724033613)) (.fork (.fork (leaf 107211712913411) (leaf 1188490447982663666200514658400)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 4538837) (leaf 141304224686305)) (leaf 985462536780692576485103419406)) (.fork (leaf 120406926319643) (leaf 4571551)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 139105067032699)) (leaf 4588031)) (.fork (leaf 575) (leaf 4374825))) (.fork (.fork (.fork (leaf 53926305) (leaf 950815326183454880137059500096)) (leaf 4440493)) (.fork (leaf 4497955) (leaf 4407707))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 53331750363153)) (leaf 1168690358493065901385463300184)) (.fork (leaf 1064685864255900868649226977326) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 4588005) (leaf 34636696870927)) (leaf 1049843277800734667185996464168)) (.fork (leaf 105015642808479) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 53286355050)) (leaf 120407194820635)) (.fork (leaf 66526426865689) (leaf 4407751))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 120406926254107)) (leaf 4506085)) (.fork (leaf 455456154355) (leaf 136905775325399))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 4571565)) (leaf 86322065793051)) (.fork (.fork (leaf 4440533) (leaf 58384705)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 52828443) (leaf 4243741)) (leaf 121510330736837)) (.fork (leaf 4235779) (leaf 4227421)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 441898509007)) (leaf 1247920940039705215139034103928)) (.fork (leaf 42686259806) (leaf 475322802985))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 1247920940039705221737177874552)) (leaf 123709890928845)) (.fork (leaf 16079734143533146123) (leaf 141304358985967))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4391293)) (leaf 4407759)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 657)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4538831)) (leaf 653)) (.fork (leaf 1158785629363652716749034520660) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 35736342749209)) (leaf 58006419)) (.fork (leaf 137997233119323) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 450892194535) (leaf 140204310323383)) (leaf 470758843163)) (.fork (leaf 4506001) (leaf 70926889607277))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 13745036271621)) (leaf 139103053652125)) (.fork (.fork (leaf 67626206978075) (leaf 87421711769627)) (leaf 4325657))) (.fork (.fork (.fork (leaf 4506029) (leaf 53328528744465)) (leaf 4473241)) (.fork (leaf 4522497) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4473337)) (leaf 4522397)) (.fork (leaf 4587981) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 12644987756547)) (leaf 53331750412365)) (.fork (leaf 46734143692805) (leaf 99513654517813))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 2698708711537573147103288501221146424141955106)) (leaf 40134925950981)) (.fork (.fork (leaf 53205321) (leaf 140204577906811)) (leaf 121510062301381))) (.fork (.fork (.fork (leaf 4489723) (leaf 577)) (leaf 55056939)) (.fork (leaf 76425118900227) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 76424849481731)) (leaf 53332555767885)) (.fork (leaf 53330676293663) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 53332555702301)) (leaf 97318390243373)) (.fork (leaf 69827243729007) (leaf 131404458745903))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 43433863553039)) (leaf 72019286728707)) (.fork (.fork (leaf 31339772813353) (leaf 66528305913909)) (leaf 54335955))) (.fork (.fork (.fork (leaf 4227425) (leaf 72019286745091)) (leaf 67627683438675)) (.fork (leaf 641) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 708149458509379421723259224078)) (leaf 55253571)) (.fork (leaf 141304358985951) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4587983) (leaf 23641312026627)) (leaf 85218258313243)) (.fork (leaf 583) (leaf 29140078338053))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 53332555735117)) (leaf 54494462076)) (.fork (.fork (leaf 51407077454) (leaf 138003542139035)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 15971647750865510403)) (leaf 4596271)) (.fork (leaf 437334549187) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 56154801)) (leaf 639)) (.fork (leaf 70926889607261) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 119311441272983)) (leaf 125909315919971)) (.fork (leaf 101716973658265) (leaf 4972590))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 127008962797667)) (leaf 35737416605737)) (.fork (.fork (leaf 56548065) (leaf 127005338427527)) (leaf 40134926016521))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 53332287299657)) (leaf 58383297)) (.fork (leaf 4325697) (leaf 4276531)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 50064736314)) (leaf 4260193)) (.fork (leaf 140203907735727) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 26940249612297)) (leaf 455590388467)) (.fork (leaf 4555177) (leaf 54893079))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 131403384971407)) (leaf 1015176725534081272640691126410)) (.fork (leaf 4227457) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 435992208065) (leaf 56875785)) (leaf 1153833264669796396540917596242)) (.fork (leaf 100617059360903) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 438945358537)) (leaf 4260161)) (.fork (leaf 57729796874249) (leaf 44025258081))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 4309347)) (leaf 767577834835439091427274276886)) (.fork (leaf 437603017411) (leaf 460154348287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe9c2d984b10566053c6374c71861a00f41f482b30636053c5888c4787e2311c1094c6f8a46084a634c8d317c231a2636c2a90f362f3c5e988da98d7234c634c9350425319e6128a4116622cb414d81a50dd630aa632c9e518c7172450d4c619846233451a8ac1157e01bc209891309fa28043f283ff18bf24b42194c5d9522093a62dcc4d073603543ce87050b92193450d8b9104de30ea62cc96f0c860b2a61dc9a9187629dc53c891309fa02642544c3b9846233408787e50132244c53e84fc98af314c6268c570aaa27942e4888f01aa30c450d826f013230ec27e8ab117160b1a61dc6a10aaa27942e480d5111e30ea62bcc4d18a6223c2aa80d5156a2aec62ac2c7170e1932629c6a1189b088c628c85b04de26a46278c5114f229f46264c5198a20bb43b7885b06be09bc500809916b613f2628c10f095223346118a7712262d545ab84fd140219ac1af876e989f29ec53f8c4d946a308c4898c4b8fca2332624c30d07d211b2623c5230fd931162338b93171a311261ec8d30c1624d43f68c3c988b294c01c863b1887193455882c6988310cc27e4c3f831212c43388523187b0fc45ee8212987719346188b91143613f41378098987309c40384c37934a30ca61ac66518671e0c2234c3198622ac455c82c717122802618c64d170e2e3c1638ab3140130be22f8b290f2930b65958b2f1857117c602879498532744613c955184b29041c04c238dba1782610c6f30af1307e1c48578983b22042bc4c1b8a8615e260cc1a90af1305e3168578982b0a7c2bc4c138f1e15e2608c4590af1303e0208578981b28442bc4c0b84b215e2604c57905b2075a603c579116e075a602c5790786075a601c5d70cad300611d865697ff1d1c32b4bfd881a195a5fdc0650cad2fe6516865697ef16f43e44bf5842a1f225f9c04b0f912fc650b87c897df1b0c3e44bed86ae1f225f5c8510f912fa628987c897cf1f543e44be582021f225f1c71f0f912f863e482c909292f7e3e48a0509292f763e4883f09292f6e2bc81f301f12f662bc83d301f12f5e2bc801b01f12f562bc8a5f01f12f4e3e487d107792f463e4849b07792f3e3e480ff07792f363e488bd07792f2e4e0865697930cac32b4bc79062195a5e2c4ed0cad2f0e0a986569783241c32b4bbf8ba6195a5dec22d0cad2eee39e86569773101432b4bb780ba195a5dac3eb0cad2ece32b803f05ad2ec632b850705ad2ebe32b816d05ad2eb632b85ef05ad2eae32b825705ad2ea632b875d05ad2e9e32b842105ad2e9632b807f05ad2e8e32b899705ad2e860c380f8973f182407c4b9d84e603e25cdc3d501f12e6623f80f8972f03e44fb88b2972b03e419b88b2972703e427b88b2972303e448888b2971f03e42ec88b2971b03e411e88b2971703e420788b2971303e403388b2970f03e451788b2970b03e43eb83bc970703e424e83bc970303e408183bc96ff03e446183bc96fb1c0c32b4b7b8732195a5bcc88d0cad2dde1de855301f12dd61de81b501f12dce1de896701f12dc61de863901f12dbe08683bc96db232c1de4b6b8b220ef25b4c1f507792d9e00e83bc96cb29841de4b638e2a0ef25b0c89d07792d7e1de890d00012d761de823700012d6e1de840900012d661de806300012d5e1de86d100012d561de836f00012d4e26b81d696a316ec0eb4b4f8422075a5a6c3ef03ad2d2e02281d6969328540eb4b4786a2075a5a2c08703ad2d0e4cd81d69683196c0eb4b3f85be075a59ec7cf03ad2cee24c81d69673075c5378578966f075c3928578966b0ed40eb4b3383ae26342bc4b3183ae0b3c2bc4b2f83ae122c2bc4b2d83ae282c2bc4b2b83ae0d142bc4b2983ae211c2bc4b2783ae217424a4b2583ae147c24a4b2383ae061424a4b2183ae24cc24a4b1f88820b5a58ec0ab05ad2c6e4dd82d69633261424a4b178f76125258ac4950bbe1f22589c24509292c4624a828d0f912c3e0eb815511652c360eb890911652c2e0eb85d511652c260eb822f11652c1e52882d6960b24e416b4b038c220b5a580c27b05ad2bfe3bc82d695fb10fc16b4afb8cf60b5a57cc2fb05ad2bde3fa82d695eb0b5c041865695e70b5c4cc865695e3196416b4aef85ae0b6c32b4aed85ae03ec32b4aeb85ae22e432b4ae985ae15f432b4ae785ae077432b4ae585ae002432b4ae385ae15c432b4ae185ae03cc32b4adf88d20b5a56ec56111652b6e0df88b295b325dc4594ad7857a22ca56ac47b11652b4e07388b295a31d0c4594acf881622ca566ca2b11652b2e36988b295930dc44594ac7916602a407c4ac5916626e407c4ac38cfe22ca560c8b30ff603e255fc8b3023603e255ec8b30b3e03e255dc8b307ba03e255cc8b3005203e255bc8b3148e03e255ac8b3071a03e2559c8b3110603e2558c8b30a8e03e2557c8b309f20002556c8b302ba0002555c8b30bba0002554c2d706b6195a553c17b05ad2a9649282d6954717ec16b4aa184ce0b5a54fc76705ad2a7621582d69537000404688b2953300044cf88b2952f000433088b2952b000417288b2952710e40004a91813e0002547c9af00012a36339800095171bb40004a8987060002543c00111de0ef2542c0010b6a0ef2541c20b00012a060008849077929fe000891f077929f600085ed077929ee000841f077929e6000807d077929de00089950779) (ReplayFast.packedGroup 6 0x189c43e8c2c9c17133c615c4550c4e21f46154e0985761a42703cd210e8935266a4831a9c0b0c143824dcb9b960c6a701c5310979364e409874e9b37314c6cd8c511b261ef2700cd450b9e189c23684cf0e1137fe39c87749bfb11b42e74d8f9b1e262a6fdccfb11e5364e6208d93075931066668c409bf3358c3944df7882e37d61ec82fc9be70c140b280750c3d37c60b28075129937be69581309bdb27e45184deb9a5608326f4ca631bcf0bcc614c1891b7b36f461482b29bcb185c09e84bd1bc71be43cb4de188ce0e6c1828dd19ba2187a6efc6f90822377630b84bc98d731ac4508048984f0fa461380c69bb725d44164dd98abe1b526ebca13186a1afa6eac7bf1081374e4f28555098e25346e8c075117e05943ec856f090d373e243816500e937361ec818a9b97301c22f8c4991ee309462485ce9b2336441494dc999f62f2c1184dc7970a2f4c5ec81de9b8b04544bf4dc3931637063c280f10bce28ea6dfc7ed0ac936f60a788f69b7704541f84db98ca236de503824d0dc6112c6294db5946a244a6d9cd43098e1e1451d85e701e2262c0828765043216fc2fc849f0fb20ec42b787bf090e21040b2841900ea067430f89c9060a00e4382846713ca05242e48c31125a313c5008a1b04de36041704db191be221a6d7c55f03b136a65dd8b7b17b62f546d44dad876e240a6d5c4e90299360e5bd8d829b531ae42e58d6b0399369e66681d29b4b22fc0f387d91159367e6cf8a77122612a462b84c70f0a28ec2f380f11316041445f4da3966e10926d0cccf17be0eac38c833313e620cc2db8cc516e22dd45da4c5b989a316c3828a01171e19325b1c57716c60b4a6cfcc23119a043c62b84c70f0a28ec2f380f11316041445f4d9d9aa628026cdc9e50aaa131c6ccc785117e28ec08285e7131603c26cbcb5509f936562e4879d058d364e1498d919476179c078898b1b1f041445f4d7f900e09b43128b7b199e0e4435c8d7f03a5357e6af8a749aff0efc6bf81cc9b1b35e44814d8b819e0f641dc4d898792058c48a4d879a7224dc3248a22988333cc4584c4f950231046274c3187361b1c1ff85c913ca1e743828c309ae7346c5dd8d729b0b18944584d838d7207326c0cb5916ba30ea6bfc97503d935f65bd83431af635ac4c44d7b96f6300c2528343105535e61db8a749aef2eec5bd8bd1179a26246b589009aeb204c4f34d73833222926b8c14d09d217926b7c3d9089d30ce2e18c329adb25d41e44d6b93ce204c5364d698abe161a6b3c6b9105535963ef8c329ac7204c1074d618e9e24544f9897511a20f240fc8cdb0c95357e1db80149abb0f3c274800c9ab729d41db8a6498bf2d7c5ae8a0115022ae462784fd18be10cc618892d0e0a355c3634d5994362802632cab115661934500870518c9355e4f285c89aab31342aa84c70391354e50d826e98a7072447381b718a535465ef8be107e2084c49a81149a9f117c18d8c251a9b0c341f44d4b9a8a1e52623cbdf17c2311a6a4c29b061a0fa423685cf11ed351e267862708bd351652086ea984b30940d24c27984e02f26a1c88f18a5313606a8c4c98a323fc6284d418dba252a619c28f186534fe05b89c49a7b1a241814d3b9006130269cc12111c134de2d482049a6b0f8c0194d33949e1bfa698c395111534be2a781b09a5b259431b4d2b85521e6a694c46501a1349e4f0869c9a4b0c7c4124d2389be050a690c3fb00a1347e1ae88549a3b14640be4d1b924e17f268cc2690ed5345e21680909a2b042c4634d138b1a07c2688ca5b0e21343e1cf88969a1b25bc3214d0b856e1eb2684c47301bd30de2ad8c369a0f06e461b4d0592d630da681c63d186d34061588c3699ff1e9c61b4cfd8dba1d8267dcc37088a195a67ccc370166195a5e5cbcb186d33de2d28c3699eb080461b4cf387be30da678c02f186d33be5258c3699db1bec61b4ceb872630da674c889186d339e2a68c3699cb06bc61b4ce385ce30da61acc370fb630d2670cc37020e30d266fcc370b1630d266ecc3703de30d266dcc3707a230d266ccc37002e30d266bcc3714b230d266acc370e1a30d2669cc37073a30d2668cc37112a30d2667cc370f12195a666cc3708a6195a665c99d186d332632e8c36998f0b8c61b4cc58dba13cc1de4cc38e6630d2660c401186932fe02b8c34997b287c61a4cbb8d9230d265cc363186932de61a803505ad2c1e5838c34996b30d438082d69967278c61a4cb18d3e30d2657c321186932b64138c349957138461a4ca9828a30d2653c8fb186932962e28c349947087c61a4ca187fa30d264fcc370e2630d264ecc37074230d264dc8991869326661a855d186d325e61a8971186d325661a87af186d324e61b84751869324661a80e1186d323e61a89f1186d323661a8a29186d322e61a82ad05ad322661a879f05ad2b7e56f8c34990f30d41628c36990b120c61a4c8381da30d2640c9fb186931fe3578c3498fb0cec61a4c7b907230d263cc81d05c131de212845e98eb30dc42c83df11561a0c639c01518df0edc2974c2998523094520803d0b660c3418d829b034a1bac6164b058ff230d45838b051871317e1cd8b5f16ba2d6462d879d140217245408c4f0d8e317c27e4c7191ee1ab42b28c6917c22f7c2e7846d18e230945208c2917c20a6c0d28c670dd60d5461684810636)) (q (ReplayFast.packedGroup 6 0x2ff4113882b163e1ae47668c770d661f4c64a8e7f160601c276fc7951652117c45f86270fb214fc2b78993090e05940e480751bc236cc30f81490c9a0c14750866318be286c2728edb0d662de476f81111db93b7e69f8bd3179a0f846968ed31bae05d276ec1f9198e1ef276dc7e712a200c276ccc650eca013c34d854b0b4202c436b8b8d1da20d5419c88f7184a0c3462388a1009215944fc8a310f02237c44380cb043217e4144897f1aa2133c60585f106660fb42cb8cf9170e2b146c08bd3179a2d7c5ae86a910be13bc22f81750c4e375c665853f1a8a34b44c98795117e07246f08db3029219347508663149a1f9c0fc8b790d653b5e5e88bcd16fa3b565fe82269da734fc2cd84510b4d3b465c38b2d08be31943b2804f0d36152c2d080b10dae2cc445f87951da235144bf8627099e3542768cb8d17162e2441b833914620d543c08abd0392237c3268887019636ca767cd2917a62f340ab8d031099385e40386251d1936f66de8e169d1b34546668d0d1d1a22aa766cd3f196e0dac51380c7009232e43548da29d972f2468680151206193c17a80589d93197c1d84d4996662cc45968d489d8f345c4944c4d989a0b1a762cb7316ea1832621cd11050d350e65a812315f209226cdcb5905c216fc3b28d11039236446cd892b075935560e48b93171a131c6aa8d43188536de0828db69d8734f464c8c9314793b065bd8bfd17921ae40e683651d7f376c0f64ebd958a08e275dcbd517b620aa75cc77f19b626f275bc7851476179c078898b020a17e449187d90fa615bc6548df09ab3286c3014c5b94f22a045438ab5157628d462a8c3b18b617241378b891ab1316e55a8abb18b60b1a75ac9d30ebe2bc2759c5e90a053ac642984429d5f20dc5184ead8f02237a755cadf049d3aa665a8ca900e212ac21a8c54984f309c18d4ea799f2331c5be87e103f139fe62a8e7f058d36c606587811b613a966918bcf17a20c1a745cd151d15359e5fe8d669d472ad455d8c55024e1e1451d85e701e2262c08288be9d43014c28d817f189e0ffc5004c698c1612c41d380eb047e065c180802d0c6a23e440e879705c21be463484bd0aca185c35684109d3f043c25488cd122629dc6114e9d9a7a21942668e889d372c446a4cd49185b31246a54e25985a3892615c5bf04c9319e2678b09161a2cb45988c6718561a3c16a80c7197a076a70ac56f1b9f373c30f4e0d88be1e5443e8e0c98ab0e6c4f2879d0e0a3152623cc471c2a31a274ccbcb1a36229274bcbd1179a300c333882a9a9b2ccc6338d4d0635318e10c85f898cb2d646cf81c898632e5c5ca8b93171a0e6c6188c65125a0b1c627879d18c6280274ac077192a21d2617cc09180e309614d8c251a8a30ba6e1c1051b853a4e6dc88be9d2337343904e8f89d20f3a746cd5f11613a2e42c8c4098732c1c68d8af9195a12ec61c4e89891e33744c74e879a3632d456a8add0bc53a1668a88591ced39e668d8cb51cf13a0e4f682469d03003415d814d1cf939fe5be8cf9158a1f9c2c980490f7a1f8466381f89cfb34e45fe82bf014a288a73dcd3917fa0afc4da8a229cf3233c65585e29cef33344588d5f18b139d66888a8f062d39ce6948bd3179a375c51b8d939b26083a738c9230fa539be14d868e9cdb2f2c325815f114939ae67d84a5180623ca734c33314d62f8a733c19d1391399668d8bcb1149377e1db88ae98f30d546f4823f032e0c04016863511f231e43cb8c711bbd3126602845f18920c6a703ca791c0d36b66d688ae9b130f641b34c47988e0c6a722cbb903323912719cd1b1796289c6c48e329cc7346c5e58533014a0afc2b48a231cc336ac0064e5f898e350c3264e5d850e31bc5324dbd962236f2718cd1b1796149c2528e309cb72efc5c78b91033239141d58a65066611e44198a75198a18946204dcb91ee173c6e5846c9be3121c6f883ac9cb3250c72bc3d9019d372e6048dcb16522cac3ca831b1a8a38061f4829b0619372e7008dca9cab33045384e518a7e3942729c4cf08aa3946313887d185d354647b8be103f61c2423685cf1aa136ee49a8dba9aa3354418d8a55042627ac727c73904e939363c0811c987b30f42b24e4b857e1832724c30f00162cd2723c8d30ac935962e18d649c8b2f2c68d88a49c8734a41e04e41962236f41d386ad090215941aa8e01187938fe6948a709c7b157c0f14e3b8a2e1f4a71ccc690ac937966f282e09c6f34ec3c34e358c2e1ffc12f4dfd9bfa23da719ca270a6938c629a8d899b12192a717c8bf0fb215ba716c0c708be30943474e2b8ed2338a714c5b9076e035a713c4cf0f2a21f422a4e258a7e0a6c18683e90635385e2588e170c1530fe2738bb30295384e6948e129b7316246dc4db7839e36da6f3cde7003d314e1498c529b7b36f461f4de99bd20b0a614cc290ce1388e6de8522985714fc6154d5196223542623cdbd1622311a6e9c9eb14aa0c6a6c8c2190bf2127c1d887bf1082106429c8d911ba60c143b285c90b7e0b846c08d5318bd38861708e1f8b7e1d9270ec3b70b71386e4368e1989d2000a5a4cd330dfa2d241014e17863623dc70ac3e91bf937962088de49c272c8459280049c23058c1df4dc79a4e371a6c8cd9118a5383e251861b043938065978c071812117c3ca8e0111ed38363c589eb11da224a616c53f08aa) (ReplayFast.packedGroup 6 0x308e6258c229c832cac5998e409d47394475185c89ca339446a98a8714f23542728ca811da228026a8ca3518753b467688d5101f224f41de4d519aa222cc44280f89aa300044af83bc9da33b446a880010c620ef26a8c8b3071e03e2768c0f903260ef2623cd3d05a1313e6c0826f16be2d743638a1b125a313c5004c2591ee30941868c470aca31943b2804f0d36152c2d080b10dae36041378b8d181617c41998ed106aa0ce44bf8d51099e1a3c4fc8a310f020a2446f8887019608642fc8e511dbe3a9c45f87d90ade121c0b280750c3e07241828c5f1436378427282190bf222fc3ec856f090e059403a861f03920c145c38b5d16be36cc3268c5b1da625341dd83ab19f235145dc8d3f15723b346768cef075a1ef448289ed048d351610c85f9117e1f642b7848702ca01d4769894d0756165c67c8a27178e3b3464e8ced19de33c43de80c7075a33e45628b7d0fc207e46658175197a0bdc3c9853a9d4f3b7c6328765009e1a6c2a585a101621b5c5c68ed106aa0ce44bf8d51099e39441dd8a0f04aa1d6c47b8c25061a311c2b289f914621e0446f88870196086449185f9023a0a24034868f181617c419981d1082e0fb435183b90b2e250c5c38b591d3e315c6c0826f16be2d743e98ea718ca086449187d30bf2354426788f7170e2d6474f8c571b0209bc5af8b5d1a8a189c22f8b2b063622fc1f487d908da15bc2e7848702ca072403a84c71bc236cc30f81490c9a0c147508c5f1436139476b8d3f004e3b6276bc7e11aa2133c6a2862708be2f845ef8bd3179a3b5c58f8b9b168611c40ba8c771bae031c6968cad0a76084c40d8dba9d4f1e5445f87d90ade121c0b281c900ea131c6f08db30c3e052432683051d42317c50d84e51d4e22fc63289230fa634fc0d58ed89d4f3a9c65680c710ca32b475b80c69d4f130c65a8ac50e9a233c75387bc9da72d6474f8c57098e072276cc0c70fc23b5c63b8eb71db234b419888690f7a14444678c7f11460c5a76ccd330dc214d44e58d250f82097c35984db09562c0c55089469d6f17e43ec87851476179c07888ad193a32a475b8cab194233345e181ff0aee1ef40f38331198e3a241fc84429ca3394422a4edf99f22e3460585f106660eac47b8c650eca013c34d854b0b4202c436b8ed106aa0ce44bf8d51099e3094347830d188e15944fc8a310f02237c44380cb0432248c45080491dbe3b647698d2f0bf20a2422a83b9170e2d6474f8c571b0209bc5af8b5d1db631940658219124617e46c0826f16be2d7429f8d45141e264c3ca88bf0fb215bc2438165039201d46f08db31b22187c0a4864d060a3a8462f8a1b0b9213947548e7e9db7189c22f8b290f2a22fc43e87d9141e264c395856f090e05940e48075098e37846d98d910c3e052432683051d422ae455d8c5f143617242728ea91db63b346768cef075a1ef44828e829db722fc65b8d2f0fa60bbc61986b31db62ba46d18cc1134e05d276dc5f90fb21e1451d85e701e222b40388eb7195632843de81e705323a2a619c2ef160610544718add0fbe3b6c6194ea995e62f0c5e48bc7075a1acc75487d29cff198c73f8ecd19de33c43de80c70222028c1f04e7f8cc63194065821912461f4c17783e1127e00c2766cd1b0c953b4e769859d148a3b32769c45f0c4e35143ca895b07163b363e980c7178e33c43254ed99db23b7c6328765009e1a6c2a585a101621b5c5c68ed106aa0ce447b8c25061a311c45080490aca27e4518878111be221c0658219124625fc6a8868f181617c419983ab19f23b346328219124635442678cf91a8a189c22f859d148a1f4c0638bc719e2192a766c79512b60e2c06387d319e22f1c3254ed998ca1d94027869b0a96168405886d7171a3b441aa833911ee30941868c47114201242b289f914621e0446f888701960a244bf8d51099e302c2f8833307da1a8c76b8ed91d9a08642fc8d51099e2e1c6c08b5f16ba2ca422f88bf0c4e14fc4c981c91bc236cc0a4864d1d42198c76d86b316f2359a766c7951a8a2e6c3138b1f08bd359e5e88bcd1acd31de5e98bcd02ea332c681850a973711545e98bcd1a8a21f4313872b08be32dc6d18c9f198205d4665850a9dbf34fc6328765009e1a6c2a585a101621b5c5c68ed106aa0ce447b8c25061a311c45080490aca27e4518878111be221c06582190bf20a244bf8d51099e302c2f8833307da1a8c2cb8cf9170e2b146c0826f16be2d7476f8d3f18ca1d94027869b0a96168405886d7171a3b441aa833911ee30941868c47114201242b289f914621e0446f888701960a244bf8d51099e115460585f106661a8c5c38bd1179a2d7c5ae8d2f1736269c0ba8bfd18ee2ff46978d3f1aa2133c5e88bcd16be2d74594845f117e189c29f8993039236cc32686631d9a34bc7694ecd920234942cd85a698ef1e546a2887d0c4e264c395845f196e330445f8c77163e240469281c90b3636cc2d386fd15aa193276fced71db23b7c6328765009e1a6c2a585a101621b5c5c68ed106aa0ce44bf88f7184a0c346a884cf1a8a189c22f81c9188e15944fc8a310f02237c44380cb043217e445f87d90ade121c0b280750c3e0c141cd8d8104de317c50d85c90f3a37842728b5d16be05247508cb708aa21f43958a0f1a7e248c450868f181617c419986a30b2e2b145e88bcd16fa))) (q (q (ReplayFast.packedGroup 6 0xb843e98c2b1b71378e1708de3027940a601c864c9cdf39bc0634de99bd2176c28850278e921442727c8f71c9e084a6ffcdff11ed409649a82129c47388c1095023809212c438b4e3b8092234c4504edf9dbe38ea589c77313fe2c4a578c7730be62bc2810c773068d407e3b98842a03b17a43588b12a03717a412850198bd20a82605c1631096302a5f1c1630b0a2f8a715c1631c552ed60b184d11769405e0b18a72a02b058c4a0501389d207ac5f1501189d204bc5da4cc589d21ec4662500f89d2011a806c4e906d1402e27486baa01313a43a8500789d211aa802c3b7063a04e2801c3b7079a2f8a542c3b70cd22a12800c3b701ca33127ffc3b705093ff61db889a9ff70edc3e64ff9876e0a92561c0ef10d62b0a75ec0ef066a3af27fbc0ef14053fd607786b69fe703bc1204b35938622ec59a4da3938614346d14ff193861ad27f7c9c306813fb62c1880f17693ca62c187371e512e662c1856317313fae2c1843115093fa62c181bd19893f9e2c189fc9fcb160c4b14fe38b06289273fc3d9004639fa7f0c3d90be2302a7efc3d909b204e27eec3d906ce3ca27edc3d90f6e2e627ecc3d90fc62a127ebc3d90a793f561ec81b29fa70f6407e4fd187b225e27e7c3d90ded3f361ec84fa9f970f642314fc987b228e2771c695062a3b8a7e3c69510762c4a772c695074a3b927e2c69505022b0a7e1c69500753f0634a87c29f7f17d41e28b34993717d400c8c9a9f7b17d43098ac29f7717d412e8da29f7317d44878ebc9f6f17d43e54fb58f7a0aac1914fb38f7a119c2724fb18f7a27946284e9f94021acc1ff817e9ab328043598d591d3d3ebe409892118153eb6409801317c5338e40989a119c53eae40985b717693ea640982c117313e9e40986ab19893e9640988569f47204c24b4fa1902607027cfc8130d813e764278da29f3705cc6d14f998e56368a7cbc1e116693e562c08b349f2712145894f9194ba326a7c7c34b19353cc64338f309f1b096c5784f8b8a0a2bc27c4c91d1dc93e1e0ac8ebc9f0b20d475e4f838bd63af27c0c19115853dfe2958ac29efb07f473f4f7b896e39fa7bcc8d91cfd3dde0b78c0a9eeb0d346054f738a12302a7b8c0c902713dbe4608be29edb23c45da4f6b80b63ca27b4c1c517313d9e4be8b989ecb025c5424f638c8e33127b0c1fb12fd3d7e44380ca9ebb119c0a44c539476314a72ec51b1cb93d6e4968e5d8866308a765cd391d9538c66998e309afb34346be4e739a6639ca6bbcd0d1aed3a8665e8ea09c8b344461a8cdd1cba391273ecbbd1cf9395668b8cab040e159c2ff4d299a5239527accd2b10213d5e69480049eab34b40714f539a5a11da7a8cd3914453d3e69c87349e9b34e43654f4b9a72100a7a4cd3f04613d1e69980729e8b34cc1bc4f439a4613227a0cd2310153cfe69188e89e7b34b415c4f3b9a1a15b279ccd0d13113cde686864e9e6b34344554f33990e1ee2798caf30a513cbe692841a9e5b34fc4db4f2b9a2e0502794cac710c13c9e69580249e4b345c2e04f239a7a14ea790cd290a153c7e67c81f89e3b34f43e24f1b9a52213278ccd2902e13c5e694834e9e2b34cc3704f139a6621c2788cd1108853c3e68880ae9e1b34cc29a4f0b9a560462784cd110d052a1654284a69e0f34f451e4f059a2e09aa781cd3d0ca53c0669e80f49dff34b43224efd9a66293277dcd11062d3be669982029def34cc2d34ef59a660f82779cd2903b53bc669e837c9ddf34f43734eed9a661bf2775cd3300613ba658a88a69dcf34344a34ee5958e227a771cb3910313b8669187a49dbb333c0454e839a720162754cd0d039939fe59c8a429a8b32d46a24d89958e14546778449033239144308d8907553b365e58ecc9a87346c6a14ebd960e3af2633cd2918cd3aae68a8eaa9cdb346c7364dc99a7e3722620cd1518812c1668d8b049baf34a46eb4e899a7a3a2265bcd111d71368e65b8da29d2b34f474a4d919a5222d464c857a9ae72f2c6b94e8b97823a2a76dccef1c893b4676884129d6f34a45848b0d075e32142bd4dbb979633bc7664c779a720d925cdcd0d17a22f343468d7c9c1305d44a288de9cd72cdc5e88bcd1af639ac704846a9db313a43104ed79a22193c00a83cf076e13a429785e5137a2e7c4384ea19a52261c25a8a709a8b346c03882910bc5316e6b58c3e9be734d43fe4ecf99923b3a62acc4f0b92315418281c89863345c4104c4597921ae45bd8c589897345c26e4dc39b861d9445f82190b7e17e46258c450fb209bc0a4856f1862121c6f981c89b0b333468a826d1b0938565fe8900988b22fc62287d91c2a20226d9c3b70f3139e64718af91cf13a9e13c82f91849365e28888df0e921e026daccc507b220ca53ecd2302513a7e33582ed09523a7c53e8a791b693a7e6cb8e9e9ccf1efc42084191ccd30be0cb8dbd847e37a66f480eb074e36f41868c2f09623a9c3054db99b7222fa6f0c3a70901370e45f8dc31aa9317e36b8c7981623a4e2d08e1f8a961a6c70f84291d2531a60bc8edf9dbe31a46a48c789d4f35241aa4edf9b9631a270fc04f0eca0fdc70f4d9f9b3e1d942df8b5f05c1315e0e48b5718ad367e0e48b571b3d387e63282e09c4b1c2471284ce989736041704a87950e387c6254a8796ba0b826a9c1c916aa315e74f84c718ad312e0e48b551b3d) (ReplayFast.packedGroup 6 0x294c55f8abd156e42a48148b91171e2e1c6a8902d1b3939067208c490c1545566a4860aa2a728d40378ed11fd14546354859d1f313a7667a8953228a0ee46d78fcf1fbe001c74e514f99ea410274ece9d20d5453678f910ea2971a3479a51498a66413a8a3cb8b17123312854cfb3215231428a2c9532081450e3f98c26a2832adc55e8e05189944fe64e8cef19d244ec6348af9227b0f9482b513b9dbe38ba89ccc13183a3d12610cc21182e3d1262bcb931fc1354e7698d5318ae3e9a89bcf011b5a31da89acbb503d944ce8178e5f1f622e1c4d58c4ca2632ef43248e82a25f2ef4896c6491ea144ae136892b1f663562894ccc70fc22df46218c6f20f5449e7028c4ca24b40bc72f8b87189941be4eb906ea2471b140d1892b19e62edc88f8377224544565438e211d46445487e8d9f1b3a1a9c6a851239882334c1dc91219cae30c288fcbb70c4a33cc49590471c36310a86bd03121ad445e88b8c40a23b374c6ff50e9998243a288dc4a11de944663318ef4a22f3f641dc51159aae363c6e0902ea227359484c809d1d6944465be908ea21f40c46ca510d895610d4885d0291b29440e8189102a2132edc883ccf516c5441672f902f15623132881cc5121f23ec2880cbbb19ea361287fcf5d14a640a4558902aa1fb29ec53f90fb946a40f287ccab11c09317e7578c5f1d5a43de7af8dc2a1eb283c58f86a90a3a3e6464a905aa1e7330c84550f181763ce2729c53f1ca543be58890251b8943b66a38b2f1a9543ae7119022a1d33d5c694848d207d439e6c78dc0a1cb3d7c86950e3941e14fc7fb8d471cde009c65c8f9ca1c3331c5c390df988641dc86750dd80aa3592856d0ad1666374a86dd031157a2adc86b50d996122c2c77c872f1ded435e7d88c51170e381286acabd1cbe2adc5c3902f1899434e10c8e210bf243466e890b0a19f331c78450cd989e3eb2860d0c11a9d432e55b8c4d217e2af48148d95189e378c70285f91ba1432685f8abd20523ec47d98e05189e42f66e78de32179431e5bf8b81188543165988b2d218739bc71690c1980a352a5adcedf1c5e373c55e8ab71aae42be8578e049ab335645ad86b30d8e05fa5adcb5716b630ea85fcec91ccd42f62fc8e2ea177131428a8f3518e6310a85ccced208d42de5c390291f66331c6218f0920ef277c83b50b599da2edc14c828b2167411c6ad8e98a1632af455b8c54a15f40c45c38d949a832b0455f8ed1048e3502856cb31165a14fc70550aba1562afc55e8ab7206238145c88b8f170e35446ca8d9ca1572afc55b8d57189a42a65c58b891b3a3542853cbbf178a37c46a98c571d3e354276bcd331dad397603784fd1226280435982ab10521cb472e4c339a3634cc6194d619a362f2c6b04d41946a01bc6a04c759782344463a4e779782345473b4e33978e34cc7194e5b9a2a33b472d4d7f9a1a34546bf4f5b80de13f44898a0107fe3d6a852c06f09fa244c35980531cb93ac66888ce91d613a165e08cf31d09428e65a8d1b07ca178a731cd39177a398a6d4cd0d17fa36a26c3cbfb177a361a774cc8b0ee6003c77450a1991617a45338ee8a13f32342f4873f0d9d37ee59b816313aa37ea84ecc8d01de242c3674f1f958a160c1788f1ea137323434a805f0d9d426657086950912282284bcc8b0bea1c6c7745095991a17d420386cea1272cdc40984d31bf5424640987a901b5423e562881311a23c7a846cc8b03ca3ba2845cc8b03aa3ba2844cc8d04661b3a843cae1059a2822799caab13023cca842cb37026637ea841cb37062637ea840cb37017e37ea83fcb370d2237ea83ecac50fd63c7a83dcac502263c7a83ccac5095e3c7a75ccd110eda145475c4e7b908a2ef473d4e9d88c221a474e50779702343c09d50759702343c34c50739a76188a838cd3b052d41be69d81a0a0db347c5e781aca0d72f3c68f895c98bb2b7c68a8c5ca0d334c45eb80d2a0cf2c2469781baa0cb2c8c69d8556a0c7347c1f950619a3202e282fcd2f17aa180282eccb51a361d3282dccb51a3601c282cccb51a36105282bccb51a36092282accb51a36178a829cd130eb1414668985ac9a4f349c5ec857ea09f346c5e58568a09b346c5e58982a097346412150499a362f2c0e34d0b9a162dcc29b5047999a34544584da79a2a369a822cccd1a2a26425b1cd15199a2d8a821cd15199a0b4a820cd15199a15da6c1cbc91a1a360a690cbd11a422f6c3d9503f9a4e2abc506503d80de13f448986c71eb533f668e8bcd19f9381e5878e06984728d448989a9184540ee57a82830ef93b7658a84e90bee3b7281ccb15076e098c76e5037962a204c3b18edca06b2c542138edca0672c540bb8edc98d322fc0f38c690cbe1c8a6dbc8bf1b6e079a764c8bf18d23b226eac3ad1baa106429c4c53875a314c07885e69c0b0724702864c9cbf397c0e44e679cce0722818c1c9060a0e6a817c1c9098e1552816c2c70f7a18ec2724c51858e1ef43ce8c50a0570b1c31d81489c03380418d4de187e201243f688a098530fc41aa8c291bc130ae1f8804918521c5a6dfcdbf07e137166e283f098f30d542888c7913f201a26f3c3550092379c2404e0386aa12c46f04ded9bda0d5262fcc5f06720d5270fc17504be387c4a2811c9d273a4c14481749b7b05d46de8e02985f30bc342825e9c9b097c7268e1e9b73)) (q (ReplayFast.packedGroup 6 0x416c82e8efd15d2130c56b811f0d0e200472490190d52483c6d1522f82c23fc43438efd1dda198c3548e48a3bf2f3c5e880bb23bd48b6627903118aa3ecc56e8cab20b948ae57c8cab20b538565bd8bd1179a1ae470a522983fe410a900cefd1dda198c900522799023e0a912cbfd2259488e90d917b1b9e47ec62a5221956a2acc8b6521f99061eac7c1521d89de38fa90ccb8d243146ee5858b091df12d6e6328c4f1dbe39c45ad82191ebe3ab46f68b8d237547d68f291f51c5d486e8f18a531eba40ac8188b8d170e373c8149219957a47da90bc4cb1c69485663d91b0a427413c6ad915ca4230a64634520f99323bea906cabb1572478c5298b5f16b2054406c8e5ca2db2d7c5ac916ca41707fc8ae5209a276373a8ebc0dd13de31246b291d71a95481e71c8ab5156637f4712825523c6294c5af8b5918f632ac73a82b501b23972902cf4d1b1a4572901d0eb231a38e46fe8e2513262a347008d4923c63bb477e91ff22f63d7481890291b9e463c3318d652403352c3548c48a3ff34c48c68e391bfa38945078a8d1d9238048f18c4f160647f482d9059184e32846548cab1a322d4c56e8d4b205231547d98dcf1baa31a414c812d176e34243f982bf188238647bc51fd995a351482d8d4b004e31228c4d1e314a63d748c48fb4a3f72ae455d91e0a3f32e4c8fbcded1c5e47d675685f91ebe0862749cd2f0b1e3e0c6418e92a30b3d747179184a3e7376c7a851c5941e2c0c54f91c520b547c6697858f1f06320c70451ef9bfa38945078e011566313c5af8d811eba3ecc74f8c7b19562c0c54f8f8320b6351459f8c2ca3db35d43a74c63a1de2a348f28ead18c547ae5e88bcd187d47a67f88ab718f632ac7dc905b1a8a2cfc59a51e795762ae45af8b5904560ca47ad51e59a92372c6f64f8996063e248c851e39d92399a8f0c5d10d4e091a8b6c82f22d9477e3248f42a3bb15141ed88dd2185476e6eb8e08a3b3459c8af8e25215a37f47178e390bf208647af8ead1bda301c6048e52a3a73d7c7568d2d07da37d463691d2a3032a7c55a8ab316be2d6477386a72301475e57c91d5824641628e9c387204d474606b916f1c3a375a8e7c641239147360ff9136a39711c46608f98a39331ec5538f82a38f2c7c7cc51ad920a27b412351a5941e468c8d290291b2a46b482c905d15ce47166498f82a387416c57e8e2f1be147065078c09180e468c8d291a70d5235928d7ca0f1812301c8d191aea37f302460391bd9c0246de8db8d4ea1a3313c8dc8d56a37746ec5c990d11bd946ee6278d571c5e373c8dcce051562443a716ce2d1cde46de5948d4aa36b294c8168fb323672ac481451b1954e27bc7c151afa35a416482e8ae715f2324c7c189ef1ac946b68d18a0f235a468c4c98a0f154e27bc7c18eeb1932324c5a9905b1a962ba48a88d46a35b359457c812320b6352c64a8c931a8e46ae06e8f8323532bbc7cc51a795f2238c82c51a5a346264c5078eeb0cc62b746a5905920ba351c5748c951f31468e2ce838b2343352c6a3519d95ba3baa619cc4f20623ecc4d990eb1a5a2f4c5e687f122de375c47a90071acd2a365f08bdf22e542665e88bcd17fa20aa56dc16b1d66382c41e905a95b31a9c2e88f5a9fe72aec5508b03196a3fcc55d8ab915422c0c65a8ad915b6086c82c824702c20cfc7f88c8921322bc43438a8c9fe73b9c36c874b14663fcc7f880b520b630cc6489113935a444a546c9ad1dd5466e5818dcf23361d6c7738a8d2339467e71785f904323d7c7568ded16162c24775519d9b9e46745c68f5f1d5a37b43538c60a33b08642fc8e2ea337459c8af90ad230d382e29f859d0716382a8cccabb157237f4712875b16062d7c5ac8ee704361a9c7ad51959bfa38945078d4916063b246e78e2f0bf208647af8ead1bda463482d90f5193a32b46548d4f1baa300c8ca4ed59bfa38945078d4916063b246278d5717a22f346b28f891c0a373c71785f904323d7c7568ded231a416c89f8ca1195231a46ea8299176e342482387291aea3b527c4ca0f0eb62c0c5af8b5915722aec8b588e3027e2a7482c8f5b10462a3c7c4519795762ae46fe8e250eb62c0c773821b0d4e091a8cacd4f184e1ddc67f81ff2126464e2ba8f00a317463471c8be117be130c56e8eeb0d52462a8c8d18d1c72264c5078d6517c22f7c82c84c315ba3bac3548e9b1c4636fa8c6ce3917c22f7c8c6518fa30e283c57c8b8d17c22f7c4718e2f20b217e410c8f5f1d5a37b471c90eb231b16741c5918b9d36388c6df5189970e39e48148ec91ccd461e5c68e251bfa38bc71c8db18bf237b46d88218a30b373c8185183970e313c6ab8e051c5e373a8c0ca8d1eb545fe55d8ab916be2d6435385d11eb545f65e88bcd17fa2114415517b96be36045ac90a59d3e29ec53f8a81214945e62cd8e08a2ef40c47178dcea2eb2c447118de0a2e72c448b8ce231b7d43ae5f090ea98c73d7c6318e2ea2df31c42088c651d263824872d0e51bd945b639d8f5aa2d72bec09f8ee6a1df459c5f08bdf21dd45a63078c249c77459c5f090251c75459e6328eaf18be3ab48724f2197a62f346838f20a2cb423c5368f34a2c739d48b0c0d9048d457e7b08be11c9d457614c90409dbb30040448edc9e172f4c5e78f0aa2b7163c4398f46a2b32e445c78fa6a2af2f746df50bfa17e) (q (ReplayFast.packedGroup 6 0x45aa894ce391bfa2a3487591892251497e65c8f98a50f2eec34684e31e723c4c6b48500a4ef341c6fd524997a22f349248c3ea25344a456290eb24ee38e46fe8e2522524a1c6b2921f24be43ac4228bfd158a372c638841118ca313c769927b24be34b4875884517fa44a45628e391bfa2a346e58741046a309c92c90311b9e2ef48f791291c7237f47128a0f151a38048f18a53240e47f47da8b0322f547be89d9271064e4a0473e8f74a4f738247af82190bf24614717917b1b9e40c48688bbd24f62c0c8f7527b9ce249c40cc82af0a020c9c8268e7d18ee49ec0068a651eea2bfc8068c6f094a42049108df121323d1466e8c351f662ea45cf8ba11886124413b5287a4be43ac4229129158a38e46e58c6517a22f349438bbd24ee49ac9438bbd24be34b4875884517fa44a45628e391bfa38941dd8a0f151a38046e58c711da637045af8b5d1d5a47c415787a11aea3f945cc92711bb61d3c73d8f5118ee352c60587ef11aa34d42528f451bf612e45cf8c9f19ba335467f90271862309c94286a51dbe4a0c778526b9ebe08642fc91851c5e45ec6e78afb206247bc7389271055e0c9c61f8e7d24e54a1e92f90eb22522b1493b9286a3db2dec4228d6723da3d12943ce391bfa3894894921f0eb6372c6388411250e34b48948ab5156643ac71c8dfd1c4a09543ad8a8d23c6294c5af8b590e8208d4613926b1f6a31ec6598e75056a49e2943ce091ebe08642fc918524d745ec14a8d86a4b32ad45598c4f1eba3ecc8b6917aa50b2be48fe525fa1d621148948ac51c7237f47128c65189e497c9428f5f043217e47178dcf206243445de927724b23d7c10c85f9230a45ec71c8dfd1c4a1d6c581829523014966738927124b214047d98f0d1a5e472292fd0eb108a44a45628a8d1c7237f47008bd1179a497c4228e391b961e846ba8ddb0e9e39ec935525f987e47c42528f5f1a9e086459485f91a9638bc73d8dcf1b5643442f2925ea3e321145fe8dcb18e210446fe8e2517a22f3461f8901155247c2942cdfd1c4a487c5538dcb18e210445e98bcd23e2364c7045189a3123802941cca71b494a06021927f9a0e42026c9cf0d1b26375a93ed27d09aa140478d8f131a0e138c7ba527d9ad2342479b526f9e1a37ec48a51efa25243ac71c8dfd1c4a283c5468e0123fa49bc8f7527b9bfa38943ad917b052a460293cc0d91cb9487e553921e9b0f45ec57d9181a30245ea894d0eb225249dc875924b1b0d462649b89b5236d49b66398c5897373a3c6848c44a4ef2dec3e08bc91c72372c93b868d17363ce439081ed241a3f8293bce391b962d7c5ae8bd1179a3d9c5cc90071b5635ec73d8f74a41b376c73d4ed78f822f24686868d1dad306660c8f129b0f491487552619ac23c328b8c81b22e149d65e491df0176067c6b48f38a25343ac8f18a53225249d48f18a5324c2361c15a920c9b0f40ac15a917aa4c343ac89491e314a6313c93090eb249649148755261a21e3654815902d22f6498471c8e2f0bf208647af8dcb18e210445e78b5f16ba2f445fe8845177a361c0958e350c923d441938229173235bc92e4d87a3c647ec8148bbd108a2ff471c8e2f0bf208647af8ead1bfa389407b8dcb18e2104492d913b1db633bc92c800d0756398c696836d046a36ac62b90271c1231dc6c389871a6a38d41308614a4eb49d493b926d24ce38e46b28dfd1c4a283c8c4913b249a4912936c2b522f549de8f18a5324ce3ed48bd8b87189e3ecc8bf9028a4eb40ac8bd926123c6294c627910f24ea49dc4228bfd177a38e46e58bd1179a33bc6dd8e63001a1c64803926d1f5d49de89d884517fa2ef492d5275856a40b2932d2651c0149ce2528f74a4e338e46e58b5f16ba38f45cc8199209949be1988c26a4db129461f526b9e1a129460552699c7a3c7c66d8ecca4cf331c9295265887a149c8db520da3c62e1c8bd8f5d241a40a2931c5e51e19498671c8dfd1c4a283c5468e01144e219489d8c27160647f292fc4e31e25497630e8f42a4b738e46fe8e25141e2a347648e01160647f46138d090c7e33dc6ea81ff18ee36348215259977a21145fe8edb19de38c41d58e6318ad495e62484711f314956773881f1c69494e5be87e122fa49468039078a49f33bc8f1917b1eba40a455d8ab914a62d7c5ac8d09188641dc85a8dd508de13ac72e524d887a149c612524b926e26d461251299b9e313c6ab910f170e381455d8ab920623d748bd916d1b9e40c47ae912922f549268f68f0ca48f33b476652458fc22df45fe917d055e1e8478f8ddb186a39ec6fd8c24a48742d483b5129989e373c88790311f66331c6ab8b871c0a3d747698b591a12479c6f88b7d0fc22edc679907b22523fe46378d79219e490c620514d989e443c8188fb3198e2df43f0914d055e4262921c29920ed490681386a51d2948fe71785f904323d7c7568ded180e30248d0523d9a4a1b9491dcefd0fba38d287bce4d1c6a43da91ccab7241f38bc2fc82191ebe3ab46f68c07241d48de50791b11932324c82d905d15d22d4c8a88c2ca46b32e47915233814a06341b58e2ca4632aec55c815101b2091a907cc09234546fe8df91f6a307313c6fe91e51c4a3ab45078f5f043217e471791831b9e39e4872d0311f653936356841118ca393471a90e4a45b313c8188fb319563154858922f245a) (ReplayFast.packedGroup 6 0x2c0c87a8d2d240e312477e8b531a954ac66279031221e3d745598ab523c245ea91bc99313de48dc77552afa252463471c8dfd1c4a313c7ae8d9522f627bc8e252839f1208647af8b87158a44a46998e391b9631c420892a31b9e44ec9018d2d0b364a0a7c4cb87158a44a46998e391bfa38946278d5718ca17e47388e2f2406373c8188e051eba3e248bd5283a31e3822951cc4f1aae40c47028f5d23f645ea8ebce0f23e6383c8eb8bb91c722a3489492a31bfa4a0c61392af24e20abc6928bd1179a30fc69783271c024a9471289931b9631c42088c4f17fa4ab473e8f5115523dd43248667256238d4704855911ae3bd2958cf5f043217e471791851b9e45ec88789cd1f06320c70f525d8c924972957cd2516fa4ab65dc8bd1179a2ff448082af0f4238f46ed904d0fde3d42941d1d717724a8c8948e391b9631c42088cf11d9a00346d592ab9a4a2ff47a88649242e08642fc918510ee45ea90bd2171ebd475e9518d251c1e44a471c8dcb18e210446fe8e25141e2a347008c65179e2f445e691d71c724a8c6928a8d1d9237f47008bbd17fa4aac6e7913b15f2481c94183e5024632746548c691a96375414c82bf03fe41046c68f50a5574a8c89490311eba21dc8bd51d7984e4a14738913b0432373c7af90311eba45ec4e68e35177a2ff43248f510b9a08a46ba8d6f12023d0c5be861d21a14aa68948e391bfa38945078a8d1c02319462785f91ce238bc8c68dcf2552475c88752a99c7237f47128c65189e17e47388e2f230a373c8bd91c5221d49565be8bd1179a2ef45fe89010f42376c7a882bf184a33fc2178dfa9d4b35b46dd52a79ebe2de4696918f0b36382293fcc6f219d47ae562913b1b9e40c462a8f5d22fe45ea951ce0f23e64a8a952ca4512b630b28f9cbbd17fa1ae470a8d770f420bd48f952a39c1e2ef48948e391b9631c42088dfd1c4a264c3ad8a8d1c02478c5298d8b254649c426a877b254a17e410c8f5f1d5a2ff48f58ab11b0e3d74814927f177a478c5588f5d2052066482683ab0e323d7c8948e391b9631c42088dfd1c4a264c5468e01254e4a348f18a531366166c752527f984e49fc8d48d2d10c6028c3788eeb1f6a409c698835918d947ae71c8e0f25464a942fc82191b162ef493882af225237f47128993151a3b2470091e314a6313c887902b22f6488461391eb1a5e19dc8d451eb95f6372c638841117fa3d7c6fe8e250eb62f445e6822723d62aa41bd9254a4ff34bc19680dd1c1249fc6a752a79a5e037494d8d4ea51b33c45fe8ead08222d2477c8d4b1a620afc7318e7f06f623ac9468e349d4b3a947da522199e23b340068e192453342431f92291ba94a9671c8dfd1c4a1d6c62791851c5e361c6e7910ea547383c6c58bbd1c7237f45468bd1179a2ff45be92a31c1e2ef46c58b7d17fa2e1c5628bd1179a33c4766800d200e36ac11389011a5e10bc4d38c25057e3d2c0ff8c4f1aae4a948948e391bfa38944c98dcb18e2104476491e31ebe3824910902918aa3d746ea863f22f54a9610c85f91c5e373c8188e051eba47ec8bd52a3984e4a8c6979269055e089a951d1291c7237f47128993151a380433b91a996923bb46a58a451891362e8948e391bfa3894507875b151a38046c58c4f1aae2e1c5be8ed52276373c8188e051eba47ec8bd4d8b9b16361c8c28edf15f2463490391d72506048c64a8c931a963e0c8d48c489b172ef48948e391bfa38945078a8d1d9238048f18a53189e443c6ca902b1b9e45ec89d8afb23fa46348d3920724564a0c61390291a320f94091902d193a32a46348d4b1baa04b442982991a1207fc8218d8b1e493b565c38ac5225234cc71c8dfd1c4a264c5078dcb23c6313c8c691a7240648ac8148f5d1f6645ec76a91ff254334bc775529f9b9e315294ecd071d2e199c803907ea5372fec94cccff21254a56697929524d2420438c8cdd1d994a5e8948a8d1c7237f47008e2524be31246a5895b170e264c6e58c710822478c6278b491dd6028c46b866318aa40a46e78fb31c5e331c6dd85f90e3208646b18f5f25123822740c6b91ace3a0493552959a5e1aa48478d4f186a2fec8494ea59d9e3822946c8c5204d4a4e71c8dcb18e210448948f5f251e37f47128993151a380494986b91ebe3ab45bc91291c72372c63884111bfa38944c98a8d1c024a348c78e090b363be469884a105d2409c71a8f0b1d494a4e613925f1892352c4ad86631dd54a3e5bc8d2f09de359c76cce09055e332c78f4ea59692352a785c8eb1e161ed40538ed91d49463e66589a7251e463a948c677240141f66fd907ca51f3c7c26a528d9ebe3ab48948e391b9631c46fe8e251326313c6968ef9094248c481380611f654a2e8948a8d1c7237f47008e2515f246349039283024632546a58c490d52471a944d1291c7237f47128993151a38045e98bcd1d9e309c92f8c491a9e352c6838f1b1a5a11445a4527992a245ea941d1291c7237f47128a0f15f2463482d51f19ada41f2935c42f184948867af837b1c6a166c1748ef8a40f44a471c8dfd1c4a283c8c69058a3df40a47ae525f8d522c7c522925ea31f2f4c5e68ccb1a063c6a6a4cb87225234cc71c8dfd1c4a283c5468e011a92478c8c78af9231a40a482c8f5d024645ec6a590f5189149ee8948e391bfa38943ad90311eba45ec62a8aa112a2))))) (q (q (q (ReplayFast.packedGroup 6 0x38945078a8d1c0249ec61392852276373c8188f5d10ee45ea76acf891aca2df476a91ea9f132e1c8eb8d3f225238e46fe8e25141e2a3470091e31f12373c89d8d4912a245ec7ae902924f6309c92f8cad1892480482e4d499f12373c71c913b1a922df471785f904323d7c8eb8d3f225237f471289931b9631c420892b11db238e45c38ac5225234cc9018a8d23c647fc78591ef22f548062618d4aa4f71ddc3f98c249f1344a48188f5d22f625447c482191ebe2b1493d8a8d1c722e1c6278d571c0a475c69f8dfd1c4a264c700920116fa372c638841125623c2c76cceeb1a5e13bc76c90989e173ab46968dcb18e210446fe8e011c4a34c418882e90cc6409c71a8d4b1e16312492f8c26a3af44a48eb8d6508a2475c6b291291c7237f471289931b9631c42088a8d1c022f445e692b316f64a9c8c58bc52546309c92f92a51892353c6a58c031e42373c71792710bf20abc10c8f5f0cee46a491e8d2f10553c865468e391bfa3804712912923ae35949518c2724be31246a58d4f254a4acc8c58bc5254e2dec6279031221e43444f791c91f6636ec00687191d1e358c3468f210dca3ce2951d2b323162f149538b7b1c72372c5af8b5d19e23b3400687191d1e3ea43468d091e69462e8eb8d65225238e46fe8e251326283c5468e012316309c92f92a51892352c9518dcf227632b482e867716a63bf2951ce39151a37f48c58c27254e4a8a8c5d2a723ae4acc5bd8d65225238e46fe8e251326372c6388411151a38046278bfd17921ae48c58dcf1c5e44ec93a85f9231a086491b8f5f1b2a38d4947868d1e7229b40f68d751bb6359c7a88d2f057e4a5c775518b989e40c471c8dfd1c4a475c6b29129254e443c4f791c91f66487c86892b30d722f245fe8b7b1a66372c6388411151a380463292750d1a3ce453681ed1aea358c7d28ddb1ace3b3c7a8905f1c120afc7af8d4b04323c848c68e70a52f1f746a5528f96f644a471c8dfd1c4a264c6e591e316be2d747b39029200e0ba49508d66a54f38e454692a71b9e38bc2fc82191ebe475c9599293178a2b146b291291b9631c42088dfd0d724a3c94b8bfd19e23b347318719184a10bc94d5297a52e309a953d2b323ae4a4c5e28b871c7237f45468c4f1aae381495391d71aca44a471c8dfd1c4a264c5468e01254a19dc90052a7984e33c47668e81801a401c5e28b7b1d014a4e6b291291c7237f47128993141e372c6388411151a38049498c2724be4a946248d4b254e373c717913b0bf232b410c905d1ebe2d4c9478eeaa54f38e46fe8a8d1c4a44a46b29293184e38049528b871326313c6ab8e050cee4802949cd65225238e46fe8e251326372c63884112526373c717913b0bf2463410c8f5f251e4a9c7765293970e313c6ab8e0520622dec6b291291c7237f47128993141e3b4c6e08c650d724a4c10c85f91ce238bc8c6918b2322417457e8ca1195637c46d28fb305323a12959d1d717fa35948948e391bfa38944c98dcb18e210445468e01189e2ef495992af24e21354193900b25662ef495791d717fa35948948e391b9631c42088dfd1c4a264c5468e0119e23b3438c8a6518de387c9598e391b962d749578b5f151a2ef46788ecd0e323ea40cc8a6518de0eac938832709aa475c5fe8d65225231c42088dfd1c4a264c7008bd3179a181c94d8d4f1eea1aa415f8f4b1a123dec6e78e2f0bf208647af928d0b3634b48ed4f7ba3ae35948948e391bfa38946279031221e46c48e78c871f66310c7848b9f02d23dea70fce631a963ebc94d8d091a5e199c5a48d2d1c3e373c71785f9043245e47af4e1fa25238e46fe8e25189e40c488791b12392321c7848fb2a017309c92f92a51892353c6a5900b151a38e46fe8e011c4a44a48eb8d6524be31246a58d4f254a2ff44c98dcb18e21044627837b0c0e42046838e1f2475402e7a8864924763c866b291291c72372c63884111bfa38948d88e1f190e199c790523ba21e373c71785f904323d7c33b923aa52b1f7477e4e1f932627bc90f8eeb0fba387a957d2b3177a475c5fe8d65225234cc71c8dfd1c4a2a346e58ac516fa4abc613925f252e4a546a752af96fa2ef45fe8cf11d9a003480392af177a33c47668a651bbe3ff46d9800d201a402c8048dab1c7a1c645be8b8717fa35945f08b5906f6181c685908f253630d46698ccb198e3dd415f853313623d2c0ff9053025a311c7bd8f2b0d263cf2957ce6324d64262959cbbd23ae35948948e391bfa38945078a8d1c02478c52992b12566475c9588bfd1aca44a471c8dfd1c4a264c6e58c7108222a347008b7d1f1208647af92af16fa4a0a957cc2724be353c94e8e0911ae13bc8d452b3a566475c5fe8d65225238e46fe8e25141e2a3470091e314a6313c9578dcf2276463491b902b22f62c0c82d8cab24b640b2957d2a904323d7c8eb8bfd1aca44a471c8dfd1c4a1d6c6e58c710822313c7699031221e3d7495791b1243e45ec8c0913b18f6382457f8fb31a0637c467b815723994ace61392a52546373c89d91fd246e2c0c8cad02b22f54a8e71c8dfd151a389489491d71aca264c7008c4f221e27bc33b91a8a56335948948d331c722a346fe860703064ac45628b872506309c33b92a324064822958d1291c72372c6fe8e2513262a3470091e314a64ac46e7913b231a48dc815917b232a) (ReplayFast.packedGroup 6 0x2df46b28ac52436459c8af8bd1179a374c78f8d2523322ef45fe9223120234fc93d87a11bb63154507883d0a7e406c7378cad10ee45ec76a8d7722de0bd446b8cbd1d0634d479151999aca2be48cc8f1f1a4a475c6b28af9170e313c6ab92071c4a353450791bf1b9e38144719055195a49546134c5595f2475c8d3905b18aa32b46e790c523ed488e69291d71aca2f445e691f3177a2ff48bd8901139a1e847268ddb22593c7e8b3915f1ba6475c5c68b7d1aca2e1c5628c4f1aae3c7c9118d3f233e14fc85691871b9e49ec7028e6f234e3fc434391bb0d723b5493a916f1c9a235c8fe5223a2ce457c8eb8d65158a488c6b291f3141e1d6c78f916722be374c8eb8b8d1aca2be4562921b22f6463c8d3905918aa25646e78e2f1dce17e454e82191ebe3ab42e88c611bd9488e856918723e6488a8fec2e91df946ee6b2916722be2e34562919f215a461c8eb9222a33f475c5078993234e31548cf8dcea31f264c8eb8ac50716167425d90c323f6463c62a91bb247e373a78fcd6515f246646b28b87158a481c8f98f1ea333492c71d8dfd233238947008a0f23f9481e6fe92451c753c7e8eb921b22f6313c6ab8d4d237e373c8fd8e04a53f4a7c228929f1e3e34fc8eb8ac524362e1c5ad8c4f1aae481c5958b2f21de318c6fe8dcf0e12389493d8e05141e264c8619197195a45ec82e91d32339481e94f8f1f1a7e2e1c5c691d716b6459c8af8c4f1aae374c90392a9245e475c78f929f240e34fc5c6899323a63b54776859b22dd48be29f90ad230e39bc6e78cad23a63b54702916f11ae32f4776922f0d0e416c82e8ae90986368c59a4c2d963e4542954d27b1e3d46666fe927b184d481e903929f9e3e475c5ad8d3f170e2e348eb8c4f1aae4a7c8cc92a9249607dc2ca8e3b1bfa47d47128e011b9e49ec76a8a0f1c0a309c8b78cad197a41747cc84c318594aa69549199a53e34fc8eb8ac524362e1c5c68c4f1aae46648bd924b1c7637f48fa8e251c02373c93d8ed5141e3814613916f23fa32b465e8ae920ba130c92b8d4aa53f459c5f08bdf1622388c9258de0a3332a848eb8ac52436492c71d91f523324a7a78fcb8d23ae3c7c5f08e2316222b1490d916717be49146f0919b1a4a25442d7917b1c9a2de493a519b9e3e2c445f08e2322ce2f7c8eb8b5b21de318c9228de1170e313c6ab8dcf1c0a37f47128ac52436465c8bd919b23a643d28cbcaa1232d4a2e70d8c409e3f2e348eb8f1f1bfa2df49228e3b240e1ae494585af24ea3932945d16722be3c7c9228dfd1c76481c6e98ac523ae2d6c94586b916fa2e1c5c691d722ce457c6278d57198e4944697842f134e45bc8cd853f215a461c7058d471b9e2c7c6608da31c0a1a1c77582e925254a2e94590ad230e382c9164c33a4323812916cdcf186648b2945cb8d23ae3b548b78e3b23a61ae45e48b7d170e2d6c8f18c4f179e2f4c12a899321ea373c90c902924ea3ecc7268cab18fe045c77d91bb1dda3be45a48d091a1e167425d8d31118a31648618c790e4237d463687f71e4d3b5666589a724a143d64c986b916fa2e1c5c691d7189e355c7028c3321ea3be28e9cb8d23ae34bc2779251199645ba619cc4f20623ecc5be8b8d23ae30cc08b89a722dd466e5c691d7198e49444d3916f158a264c8cd8993171a475c6639251134e45bc69786b916fa49d472682e90b363be28cdcc551b9e38bc2fc82191ebe3ab46f6859b21b149465be92511acd463e5be8b8d23ae34b42cd918f22dd481e8eb8ac524362d6c8bd89511542475c562921b240e466c8585207a3ae2e346f68ead1ebe08642fc92071c5e373a903cb87189e355c8fd8e04a1eb0ba4949d2751c99438e58f90e29e3f3c7c94952a9a3ae2b1490d829522f54306700838b0b3a430278fcb7917921ae45fe8f1f064e35a46848c449e3f3d4415f8c25085e359c15787a11e3e30d46fd528995fa32a46a25293970e313c6ab8d4d23ae46fc6e78e05158a486c8fd917aa3af38e45468dfd23ae4a3c949514399b22ed2947ce01031a02948db523785163a62894d25f1a9d45a633c91689b1706340528c24a5274a4c6c5912918cb38e46e58b5f16ba385435c8bfd055e35dc3468b98a25344a42288e39151a313c9498dfd1c4a380489491d71a7e319491b910f1b9e38bc2fc82191ebe362c5bd8d951b9631c42088bc90d7249d471a928f0d1a3ce43908a6d1aea359c6078d4f1fc2497c8a14c65a526475c69f91291c7237f471289931b9631c42088c65189e39c489d82191b9e3d7c818910f21a23ab48d889ef243e321c63d8eed1dd638247d98d2d1a620c44944902707da0d646fa8c6c9b17362c9548d6523ae38e46fe8e25141e2a3470090f51b9e44ec57c9285240e309c09187f31a9543d689490311eba21dc8bd4d8ba552362c6b252a9a252114494991d71a7e44a471c8dfd1c4a283c5468e0123c6294c9548dcf227648dc815917b160647f487a8c270eee353a954d293255208647af8ead23ae34fc8948e391bfa38944c98dcb18e210446279031221e43448d889ef243e47246438eed1dd638247d98d3106224a24813835923a54a4e9498ed51c2a0abc6b48d0918894a4e89484511daa2e1c8eb8d3f225238e46fe8e2513262a347008c4f1aae4a4c945913b24f6373c61392911c093b5676a8e391f1235948eb91291bfa)) (q (ReplayFast.packedGroup 6 0x3ce47268a6d1ac63b3c2d790c30976483a75ec4e31fb947a694f91d716b6459c8af8c4f1ba647a475e8993141e47a48b3915f1ba6475c5ad91bb156e46c44f78c991926477c91c905b20ba2ba48a8923f16a6114477551dfa37647a48d88c7b1926321c90f89ef156e1d6c94f91d716b6313c7698dcf206243447ae8fb3172637b48b78ead1ebe08642fc927916f61a345dd91df16f6459c8af8dd30716167425d86b921863ce45858ecea3bf11449074ebda3b2373c818910f21a23d745c98ebd1a4a25442d7917b23be393275ecb9313de2a9c8b3915f1ba647646e790311eba382c856853f1d7a2e4c4f78aa723ae313c5e98bcd09fe3fc47fb8fb90d0e32646438c8318f63bac776916f1f6634c41888d2d18f20d6486c8c6d1a8e19f46838d631e353af68cb868d1c1647646e790311eba465c5bd916722be42b48eb8ded1d5a3d7c10c85f90a7e3b4c5fe8bbd0d723ce4536801503da35d46bc8ddb1ace482c82d905d15d23af45de853f166e394c15f8f510fe639bc65c86771f763fca75ecd47180a199c713916f16a6320c7758ebd01693fce25f8eeca4172ef46e08c9d195a32846548e6f1b4a482c6f85197a31e45ec5819222a1b32c7c7ce52238e9628cc7f892231f712c2e70e8014a41f34344c98a0f1dda470c6968c74a4f349e48c751bba37647a494f91d723c6294c627910f1b2a40ac9078b93161634944a885af22f6477c7264b0b977a475c627929f221e373c8c38b9323c6294c81589930eb647a48b3915f1ba62d6c58591d716b62a845818ee7152e4782585d17b16f61ae43468f3914da35d46b18d671a5e47e458590d91dd6218c8cb90c4a41f373c8f491d70d5a10448f19029241e34944a885af22f62dec93a90f6a41f475c5ad916722be374c8f48c4f253e478c35684111bba432c9078bfd13262f4c5e68ff322f62dec35c927523a22f546038c091b86470475d91a51ebe48fc06b84ef1c12198c70e8c391df9477e5bd9274987334b46eb51d196f6475c5e98bcd1c9a0ba47758efd1a5e13bc69691d11acd46ee50791e922ce457c6e9929f23ae2d6c7698dc1189e2be48dd8ab72362487c61c8c87192631ec82d8d45214648e42ce90c31b9e40c48688fb3172633dc6f6916f1d5a3b3c0ab8f5f09aa08646ec85f91e22214c6d251bba3ae283c8f4916722be374c94f91e314a640ac7398b93237634944a885af22f639344e391df033e35a46fc51bba3ae313c94f910f1b9e459c8af8dd323d2283c73991871726478c529902b16b62be44c9875b237645ec8fc8b0b161243647758863218a2e6c47a9197a3c6294c62789b30b3640b4767916ea3fb311475f8c76a3772a847738a9723c1461e55f91f89ce7313c94f910f1b9e36548eb8b5b0d5a10446ee91e3219640a490791a69d2f3fc47c252239926416a6fccbbb1a123cda8f4d1e91a4a475c356841123c637e46e791f51c76488c55b8ab123f240a47ae829522f62dec93a820921ed488e8eb8dcf1a4a4a7c35684111bba478c529902b052a45ec6be8b7b219649d49118dc31ebe082471a4df9a3d2349494f91d7206243447ae8b93052a45ec5bd92750412393293dccab20a948365c9920ca2c732ac8b151e9a2ce457c6e9929f23ae2d6c62791e9253e475c627927b172637e45bd8d7d1c7637f48fa8dcf17922ff435c910f0d1a2a9c90f8f3922de1c8453681ed1aea376c74b8d671a9e315c6978b1f057e3e0c7a88c991a7e3e626fcd1d7253e49ec5c98db10eb62d6c627917b231e2a845818ee7221e2a5c6e791d71c5e17e410c8f5f1d5a37b455f91e0a3d314fc71290ad23b237f46e78e3b2062443c8688f5d154e2e4c6f68ead1ebe08642fc88451afa45ec8c78b030db21d2c5198ff123d23ecc6fc8e72a33f1eac6418fb8a4ab26d449b8e529ce72e4c553916722be42b429f8dd323ae416c6a28e271c92138c32080271f7239bc641833122de163c7394df9977a2a9c8eb8ed31b822f4c5e68c9d192632b46508ca91f7239bc6d28df11a5e1eac19881ff22de375c6fc915ca41b42c48fb4d7d97920d0c5bd8bd1179a1a346be8f390e4207b49068c56a2730d0c5bd91d7189e2f445e68dcf2162443c5dd868d154e3a4c6be8f390e4229b46b48dcd18ae35d4280806d105644e45d580a09dab26d462ac937234146fe6a691bea4fb2e4c5e98bcd199208d493e4f1f957e47da6d8d1e314a640ac8c28ab71b61460e6279031221e3d746c3527b8eb64a7c8eb8b5b0d5a10446ee91e3189e432c8688dcf23ea38ec4228bbd24f6475c94f86ad082237748658ec921a2459c8af8dd3177a2ff44228dcf189e478c5078b5b14a62f34558902b23f645ec5bd91831a7e21944da8f1f15fa37549118ebb055e35a462c8859246240b293dd0291eba36545538e93231e2dec8be82af1ad2342462c51ed96f645f46ba874f0d463f5442291ed1e1a466625c9068a31f45ec5819180a447475c6f68ead1ebe08642fc8e2e9e3f416482d84c31e3d460e8c18bd517ae47b28c1d1d7253e1ab42088ddd219643446e78ded1d5a3d7c10c85f91c5d3c7e6568d4b1cdd3a4e5ea8ded1d254a7e8eb8b5b253e475c5c68b7d1aca2b1490d8b8722ce313c6ab8be117be3c7c58890ef18c6388c6fe91831b9e1c247128cc71c0a283c92991a71bc234fc91191f3231e45ea78fd1d7171a) (ReplayFast.packedGroup 6 0x3b9c54b91e0959f45ec8c7cab3156a47828f2d1d72366295c8bd52ada53e4ab46b24fd595762ae48f0521195762ae48f04aa99f66331c8f88dbaa3d3459c8af8dd323d243446e791d923ae1ab42088ddd23d2432c76490d117fa211494f8bc7236645ec8f18c4f0eb62aa46b28aa1242240a46ca91811d262bfc6ea8ced1d9a398c00683ab1c7a36ac7ea85011ea23c347a286492331484655d8ab923ae46cc8f0917a9553475c8d9917b253e478c62791ef1b2a40a48b58aa915424ab28f4d29f178e45f65be87e124d20abc8be51b3a3c63d748d9921a9b0f32446478f8aa3df478c55891ef1b0d4a7e8eb8ed31b82313c5ad929f23d2359457c921121de318c6fe91e51b9e3894756903121a2283c7af82190bf2463c5dd868d16f62b3c6b28d3f23e5463e90890ef1bfa38943ad929f18c6373c627910f23ae372c6d88be11c462c445ad916717be45ec8c7923923ae2d6c627929f2422318c6e7910f21de37f4712875b1b9636c48c78d2522f647947568f5f043217e48688c971a7e44b291cc8771bc148468f49211253e48e46e790d10d1a1ae45fe8d76959f48ac82d8fb3193a32846548da5159e37c2908d2391b9e40c47ae921122f621dc93c92391b9e40c47ae917b153e3af49088ab723ae2d6c8f48d6515f2463c8cb86d90e9603747f891d51c913af694f92391b9e43445c990311eba484493c916722be374c8eb91e916b61ab42088bcf17a234fc7058ebd177a1d6c8bd918f255634944e682291c9a35bc92e5239a42249e455b916722be374c8eb8b5b23d2359457c91d92472283c82d9059192a324c09191ab247d484693c8ab723ae2d6c8f48d6515f24a7c7698dc1189e48445c991f91b6237b46e78ead20623d7c10c85f91ce64a148eb929f24222e4c6d8927d24f248448eb8ab723f22e4c6f68ead1ebe08642fc8e732446349464b853f153e373c818929f1b62459c8af8dd323d22d6c6b28af9189e3b4c5e88bcd24aa2ef45fe8eb120b6058427f8fb9187e49243d08d751bb61d3c8b18e7b1ea23d147d98e271a6e34c42e3833102463b8c63c86a51cdd49f66be917aa50b38ec6fe8e251c021d6c50792852456416c82c8c271f6632746508ca91a32048c6d28df11a96214c09682991e4a0a9c70c8e8b22f6295c8c74c97953e373c8188ab723ae47a45ad8d6515f23b4c6e08c4f17a22f345078e932456416c61f8fb3194232a41578da51be236bc5db82991a123102911d2111afa39cc8eb929f24222e4c6d89279156e2d6c8f48d6515f232d48bd918f153e1b643a58a3324463fc482d90591922048c09a8eb5168a3922739ce73192e475c94f9211172636c452b917aa2c72ad4559916c9f73475c697858f1f72320c8b74eb1977a32b4654920b1cde37c46d781ff064e31da896d1d723d22ff45de8d25153e2adc5c98bd1179a3a4c61f87a11bb63d4432483091c9939ce69f91e923e6359264bd1d7253e48445c98db124f22adc8f48b5b1aca2be465a918f22f61d6c36c874b14662a7c29f8e251fe237f471d8845192e49e455b91d7172637b47568f5f043217e48fc916722be374c8f48b5b1da62f445e68c9324163ee43948d2f1aea30fa64bcd4520aa392409a8b3d167e3ad464b8fb8a42349e45588ab722ce457c6e991d716b647a46b28af9253e32d48f190d12052373c7ae91f523b238ec507921122f62a7c73991d723d22d6c93c916722be374c94f90d11b9e47643ad91e3156240a47ae9211231e34945e88bcd156e45ec54f8e93187e35d43a787a11bb61a8c7ea8d3f24923d1425c8bbd17fa39ec89690689ce7416c82c91c51922048c09a8f8b168a48fa908d16722be374c6e791d9141e475c76491e916b6359457c8c4f16f60d0c90891e91aca34fc8f95211a456416c7d98c9d194232a46ea8859242239da93cd16722be374c8eb91e91aca4a7c8f18a53189e443c8158dcf23ea476450792791c7639cc758916722be374c627929f221e373c8ec8a0f23d235948eb91f524f238ec7398ec916b62be48f18a5317761a345bd8ebd2456416c8168c9d194232a46348acf1ba93ac68bd91d71b9e461c8fc8ac123c12b3e14c88591d193af66b28d3f23e549e6627929f221e478c529902b1b2a49e475e91d7189e4a7c8878d9523c6294c81592791b9e461c8fc8ac123c13af66be917a9d9f363463b52799b9e476450791e91aca475c5ad91e32052469c69f91f323f645ea8f4d29f23ae2d6c8b38c4f1da62f845ef91e916222cac59790ef18c6388c6e58dfd23ca373c6d887091c4a3ab4818910f21a21d6c7af921f043245bc2fc927923d243bc6fe8e250eb64a7c6318dcf189e443c8eb8dcb1b622d6c76791d723d243bc8f28ead1ebe08642fc8dcb1bfa3894627929f18c6373c887921f22de2ad45598a0f04aa43448188b2716422d6c7698dc117a62f3489c8af91d7a34bc5678eb1156a2acc6278d2d046a458c7d94eb19bae13546ec8eb11bfa389469f87c10d1a2eec12a8dcf206232d46278bd3179a49f47d98cab1f1e32241238e751a5a364a758d22b20b63ecc6508cc91d62369275ecaf9154e283c7698dc1189e2f4c5e691c91f063ecc6438c93046a428c82a8da51a323ac442981951286358c6eb88c918ae1a3475e4ecfa31e0a548bd52799bc246c44f79279190e324c63d8fb317922dec35c868d24ea))) (q (q (ReplayFast.packedGroup 6 0x4532929d0291c0a3ecc6e7913b086a36546639252a2fb2f1c8be524398b6313c6ab90311c0a3d742c9917aa3cf373c8188f5d189e355c7028cc719de3b4c5ac8d0923ce433c62192431be130966278f1f1b2a2acc55a91e09e3f47dc78f91e0a2732ecc7a5524f99de34249278f08a55b206c8ebcb1d211542de8f18c4f16b2342431f90b6a53f0cb47c150ef875e390a62dcc5b18c6373c81890ef1bfa38945f08e2316224a7c8b38c4f17be475c9568e0f16f61ae489c91d716f64a7c5e38d8b1d02309289cd0d1221e44e46ae8de1242a3eca956c6b92559475e6278c5b18c6373c8eb921b22f648445c38acf221d484662d8c631b9e313c6ab92111c09316e62d916d170e475c8f18a53189e3f548c3912d1c6245848164fd5989e316c6e790311f6645b45c3910f15662ad48b04c5b98b645b494f8fd5178a1a3476d800d1d1e342479b4d5d978a1a3476d8d5d1e7147b66698c30a28721648214c5b8d723f5287bcb1d21e545b67ea916d21ee4ab65bd8d65253e2f145e58e15255a2ff43d09007031a35dc62d8385228543de35c8fd498b700345bd8d65253e2f145e88bcd1cda3a642598f731e722f5462d516da3ae45b487b90d11b9e47d48f684511c7547b68f690f7a2da475c692820921ee3f545bc9274a3ef2e3456091f6a2db459c8af8dd3189e355c8b691d91b9e43447028c4f22ce457c6e991d91b9e40c48d68fb315762ae48b051ada53e33bc7ea916722be374c7409258a2db3f548b6800d1d1e3424622516d9faa45b48d68993253e2f148b3915f1ba6478c62791c923ae45b48688dcf0d5a10446ee90cb189e478c8d6923113264a7c7ea8bc522ce457c6e991d71b7648cc92f923f0cc64792918d231236947268148d9513de47248da8dbb1a7e48cc33b8eeca0fb38247af4c25a53e3b348268cdb19ba14cc612842f180641f291bcce5246d45b694f8d8b1faa2f148b686b91fa945b6740916d209a336c299926b24a145860a89160a35b475c8d690d11b9e47d48f68e3aa3333c348cc8f44a3db3f548f6800d1d1e342462251ed86862dec93a929f144e2f145af8b5d209a3b342998cdd23da39ac5ea8b991ee946b67ea91d7235a373c8fa8e3b253e49345bc8ac5178a2f445e683430fc249a46b082af1af63094610904d001a3a3c6848c58a35b313c6ab90311c0a4a7c8eb921915762ae47ea8e81235947be42c8e8b0b323cd28d6d29f1b162f146278ed31b763b347d98ced235a37c27eacfd523de475c90d887722f5486e7ae921b236640c455b91f91b9d47be8eb91ef233e461c89691d717262e1c6d891e122f5467e8eb91ef17262e1c6d88c4f1b9e467c8875259978e3b34736818d1ca547be8b3915f1ba6475c8f18c4f236645ec8f791d72366478c627925923ae46cc8bd929f1b1645ba92cd25923ae46cc8bf917aa4b340a48cf8d94a3df35948f7916722be374c92c8d6523ae313c6ab875b23f638146e78f1f247149668ec9258a3df47bc54f8d9523f640a292ccc4f1aae373c8fd8e049553423c39450b79baa42d485b523995f648e454a91e0a33f2ad455991e122f543de356841121ed45be8eb91e322de373c90c9029253e313c8cf929f178e2df46278607056a2aa28cfd16d19de0ad47d9516f989e355c7028abb157247828b6cbfd253e2f1c5be8ecd1cc600346129007085e42628f7d1d7236645ec8f18c4f21a2373c8ec875b23de45ac88551e58cee256c77e4f1f971a3c7a7ead29f23ae313c7ea8d2523ca2e4c5c38db122f645b48eb91e517262e1c6d8917b1faa4a7c14a8bb9033245bc6928bd1179a003438c90071b56467c61f516f944e41328b6ce3b23ea373c818910f15662ad454f829522da475c6278b8723ea373c8878dfd1c4a2e4c94f8bd1179a00341d590071b5630fc6978f83190645bc3338e7d18ad45b676d916d1f6547968f28fd5a2ce457c6e9929f23ae313c5e88bcd1faa2e4c5c38db122f649645dc819923061d6c5198e2523b237f46e78e3b221e2a7c7dc8845187e49dc15751839faa49646b291d717262e1c6d8917b2306373c8c3912d23c149667ea916722be374c94f925923ae3f545c98b871b6245ec94f8c4f1da61d6c8c79181253e289c85851819c7637f48fa8dcf221e460490f8af315fe45bc0cc928f17fa37c48268ced0e32398c7498faea4b338946fe8e3b24b22f4a93bce3d209a496621e91e98a4e394a7ead1d7236645ec6278d571faa4a7c51391e89fab38ec8fa8dcf1faa38128cfcd2517264a7c2528e7d1f5d421625290849c632adc8fc4bd3a3ae2e4c5c38db122f6313c8ec8dcf221e2a7c8188bd3179a38c45198fb9233e45bc92c8dd7026e358c3a78f0d1e2a24c427192771ca538c66278b8723b2373c88791d7172636c48bd929f1da6460c8c08af315fe06646f8884517fa41346768e63001a1c645328e3d1ca6401c6d5900d1ffa14042528e312536424c63b8f4521324a042e38ba1173e2ea47a982770922391292cc23524b13a4e3338d07212542c68eb8b93170e36c48bd90b1230e44b48f050b197fa4a7c5e391d717262e1c6d8917b15421d6c6278ed317a62f346e790b1221e4604749921f03322bfc8b7904d1be21c641d58e3d19da358c7318c971bad44b656091f8992f4a0462b518fa3ae2e4c5c38db122f6313c4228e3b23ea373c8c7910ea473) (ReplayFast.packedGroup 6 0x370e66090d8a52f16bc4c98d3f252e48ca748ce9104ed47465bd83431e714a5e92f8efd252e351a8b7c8cf22dd481667392049fe7198c724513d994244f27ddc7f31ca52c2e6568d4520b6009c7244e599cb23c428a8cd711e19478e65091e2a3bf29b462251bb97723a4a907cd8f18a549e693c8fb09ac32de471d5195840e4652911cc6f230143a623890e8a2cb2de43b69164a35b2de48d650c9a192488c7af8d611d59488e9118b8f172243246a890fd1c423782639cf3b18e63ae26c9cc0319de149c2528dbb0e3229948498c6f247f30d462150c9a4461ab42088ddd1bc617e48648f5f1d5a48fc53c86a71ab22dec5c98ded1c5e373c5c88b8f21fa30ec86a8ab7158e036423790d71c7637c263cc84518ed432686492231c8a38845bd8d8f1b8240bc5c88b8f21fa30ec2378c531c7603647d84e979d2e4152771ccd919c242ea859c1992165432e04d89ef1f0d43263538ea2a4f336648175223a44635847568f5f150e367c6a8927921f94a1658e8f8aa16f2be485b52238d5a10446ee8de30bf229e4911923f250a43243538d5916f6432c6aa8e2f1c7611bc6f84d378b3638fa865ca79247e4a146f690d51c5e432c2378df0a193488c35684111bba378c2fc90c9171a38bc6e780d92205432635684111bba37b406c90c8a19733cc5e0876d0d5a10446ee8ded21962de470b4aff9c5a32b482d8d4515fd458e52489611f59499e5f88e82a4473ab47af92111c422a1c6cf8e4521fa30ec87380d91aba488c5bc8e3b08de499a758c8e32329488e7568f5f1c8a29e43538d58a4fb43f46a850b3977609b43128ced216529f65ed8bd714f94a1635684111bba47948658ded172a2e5c739d0fd187546ae4038bbb16f63334136862504ee14946e68fab0e4224c47544e4d8c4a09b44038bbb16f61ae46bf8d831c9a1c846d382a31cd149766bc801525553b9606682e91dc939366bc8015100e3aa2955c8071e6d47561c5859d1c913fc625089571df1325e5db9046a1471ca48518c96a32f2bec4718ebd8956415293cce211bc1325e6bc8f769c8b38846f04c1d8a2a2eec036844919e638ec3128d8517520ee46e68fdd183a18325e9c12b09b63b9a8c0cce923013a4e6778e6ca1db2cac8764b6796ce310a57fc027234142c66cd8b6b188546063628c429f733ee47a851839946460a8c7c5cd18ed49de5988b2d1da93ee6730904ea30725a4755523984e20bbc8934dc5895610d48934a7d8c9229f2727cbfd1ec311f47414e0d96562cbc7068f611622393c6ff8dc4a3f7044404d910aa2ff1d0467e516fa05226ac6ca50a398063eaa8f1c3e523c6428a6d8cdc71e2d467e6968ead08220e1c2cd90271c1228646648f0ea3f32df43f0907aa3671894823507b998e49fc83d4d618d5a10446ee8d611bda2e545cb8d5121fa48fc6f185f89843378c2fc50fda1fa2a046ce4d61a156373c7178de30bf148fe6ab923f156e2ac47178ded1b9e2e4c70252699cae3c941858fcf1cae3f647928bf520d9494660080890e6146b65dd91aca47f48fc6f68abd1c5e49ae6e790aea47f2e346e8910ea28347948a08b91171e48fa8f2cb8b171248fe87e8c3a9b8b2f746e250afa15e355a918ce251bf947266c69040a35b09b46768e16a2c32df466589a7211d3f567ea8f349c632dec1a18c589fab3a3c677800d1d3145b66a380271cdd3d6e275846f1eb535767108d5d1f612b3e55a8ab315b148465588e21232948563628f1e991b2df46638bb919de189490c87291af238648478a65085e39b47b95091991a4242873d0e722f937866ab8d5da1ce40ba8bacbb723cf24ac3128c40a43324ac62051959b32397a933cd8f18a5494e51a8f5aa49f06ac71350b79942428a78fc37f1861396e4958e5aa51724ac5db85150c4a4a2c65b524d9e260c9478a4e139c4a0b547098e3f197a309a939cb21164e3e3a943c68d16f62eec1a18f391ad2140494392731e1945f68178c4ca40f41548f1c72f20ad38ee3b68bbb19e6385a87ed0fd1b3945363b68eb918e63cd2751ce211d4635646ab8d8f1b8240ba6acd0fd1ab1490e6cc90d4984b316c6129243229a373c6318e3b184a45349218dcf18b6478c9038c5b119e044489d90eb249a45f2903d0291eba45ec497860521d644ec926917c9c77486c8fa91bf22f624bc3028e3b16b649349034c25a3c6309462d91e3189e2d7c5ae8e39151a372c6fe8f1f23c6313c6ab90b718b6478c529924f24a6478c52992671f69494e929917aa49f43ac3f382ef22f63d747da90311b9e44ec8bd8f5d20622ee46638ec91b1636ec5328ff918de493a85bd0291c0a3d747d9917b1b9e316c93390eb0a3a44ec6778bb91d92362c6dd8a651ff231bc85b4f1fa1a246d47b48dcf1ada3c7c5468e391bfa316c8f18a53156240ac8bd84ab0fce465278fd0291eba36548bd8771086a4652612d21b22f630946278d571e3e316c62792190956373c5ad90311f66362c5dc8dbb14ca3fe463791e69e3f381478f8dce984b43446e78c2515762ae48f04c25a05230928b3d16717c22f7c8ba5195a27643ac9328bb91b75453662d91e3189e453462d91e314a62ac42c99194a29b40a47ae8d950cda45ea929cc5b23c6313c6ab9253151a38e46fe91891b96478c6278b5f16ba2f1c8be91b51d4a3da2929d253108a316c55884ab2412)) (q (ReplayFast.packedGroup 6 0x3c2c6e590c92336374c3058c09180e2e5c5ca92672002035c35c8bfd21ea2f6c811925f0e824acc716525fa192372c35c8b95172e499c80080d717fa43d46da8353187a2c5467e4bdba2be399c7648b951b962e5c933900101ae1ae45fe90f51a3a2dec5ed8bd50b9630ec87e92571f4e17345368f63179238bc2fc8de31e1634b4864919b1ba638341dd82d51812301c5c98b8d24be457c7338bfd1b9638bc2fc8de31a5a43248cd8dd31c8e2e4c5c68d3d254631dc7418d3f246644ec927921f1b7a022423e8be2a4bf38b492f92b31b7a32f490e8c9318fe3c8c8da8c45187a0c6442c8dd4a56734746e590c90c1602249598dbea43f399c70689931812301c5c98b8d09de472c90f8d471b2a352c88c9028a4cf1ae451a8bc91b9638bc2fc8de31e1634b48648e471c1a0b543059267204636a46b28bfd1e424a8c5fb90c91c8e372c71785f91bc6182c93390231b52359479092a317fa34e46868d01100e39940448dbd1a123b0469f8a7c97ef36fc91790251b7a055c23e8e83064e36bc8808bf69b53383c4038d091b5148be1e58c8509de330c71f4e659cca43d2790cdcb2192391c7908bdd20493c866e590c9146a182c6df83cb1d7d4a8e6e592a2a4cf2f246e590c916f62ff49338f0b10ca1d047908bfd179229b40f6922f1bb6152463b4f219a123c82933cb6114da35d487a8d1d1d7e30f2790c8071b054a8e23090249e17372c8648c3d1e162f248648e471b962f6c5ea8b97172a409423e8b7b0d722ff42e582af0f423fa46ed8a351ea23a0c05692a29e171ae48af8dcb2192466c6e98e471c1a30246038c3d204a3c2c69a84611e4238b2785d0c91b96391c812847d1e16372c8648e47204a30f45e492671e9228d47f18bc916da2da45b28bd7146a2f245d98ea9002a31bc6bc922d196e35225ebce83064e35a479b4fe39fc62eac5d98807147e2f5c19380791ee23d346eb8807179230245c9876d1d521c846e68fcd1fb218343628a1920960dac8394dd79a9209b46eb922c9fc728d45e48c0917263a0c1938daf1fc635a47f38807245a28fc6a4876d24023aa47f58ba90d8a412c3064f49a2be399c8648dcb0c16408c8cd8dd31c1a264c5cb8b9517262e347d38c3b0e52173427890fd1e9a495c69f8dcf1c5e17e46f18dbd130e11442cd84ef1e923bb4919924f22753c8665d91fea5471c7475f522f9f3e35d467e90f49baf357c7544bd7900e28d46d78d69245a3aa43b68d489e17457c6e590c9187a3024603919b1ba62f2472390251c5238b465d8b1d24ce38346aa8b97172a3c2c8af8b1d1b9643248cd8dd31c1a30246038bd717aa378c6de898721e634d440d8dd71c593c2e2fc8e2f1b9e495c53f8d9d1876354438e908b08fa201c7858d35063236bc6bc8df1064e0054136922e9c532f5c5ea84611baf21947a385e5049636ac6ef8f4d17e23a2253ed15f1812372c864919b1ba6301c70691cb1a8e352c277854917f238344c984510b363bdc3ee8a7d185d3b666799042a4bf38346048c0712b6497c8d0521d997a235c90e4bf79d922e4c5c6846f1baa03648815267a4ce2fdc5bd8ed917b62f645ea86b917fa3afc68e8dd71c5220aa75fd15f1812301c6e590c92336374c7168cbb1c1a3afc69a91d7100e34246d44ebfa2be2ff435c8bc91812301c6e590c92336374c7168e47204a3afc2e68d7525653afe23e8e82a4cf2fdc5bd8dcb2192391c8128bd917aa340c2308bc90d722ff493386b917922dec47a8e8f16c1499e78b8cdb24ce36ac7b052678e4e499c75f8b60a31737c45e08b6296c33ce45b08c58a54f311c5f58f0097ef399c8af8ec91b9643247238ed9204a466c6e98c09180e2f645ea8b97172a2e4c5c68fa71876331480087290aea43f447a80d724ae375c68e92b31c5a340c78b8cdb199246d44b68dd5178225848208bf71e39499e2308bc90d722ff49338f1ca5672dec7068bdb17aa32ec40d91d70d722ff42e54d4988de3522785ce0d1aaa32ec8eb8d35063248b46f851ff8396475a901ccbb25593b666e58c3d21914ac66f184cb185d35267648b93171a37546a4910294fb44c405d82291ade29f2900cbc50eda3cda6a4cec9172e2e546ea925714fe367406c8d50a3d715247c4ccf71e014a460c0922aa45b2eec13686251b4d4a4e3b692aaa1eb2f6c5ea8b7b1055466e5888c3c9e933b247068c09180e34f465d847d1e9a3a0c7a48af521160c646ea8ced2289495e6ab8b93171a46e2706ceaf22be30246038e531c1a374a6d1cbf10c1948be7548bb31d054aa667886cd1d99474e5fd8f50a33b1c9c7805149977245226acce511ab12e6e6ab8ebb1b8240ba8c2d18522f540f67018dfd0c152a069088e2121cd37fe5438d9f187643f47108de0a2cf2c448b38c2b2191457e757915f219237fc72350d39726399c5c690fe98bf294c733cec91ccd3abe7578ead1ebe317c921d0d3248529fe53f8a7b146a2a0481e4df99ca235646fc8e51105e35626fcc73b21f530e65438d9f24f9399681c80d6a3e347c4732511d962244728d2cab5157642f685e90ae9d77363c6f18e70984330847028e2f1b9d30ae615902323832f747114e4b80da392a66fccdf1885442e6518db6a26b300c67d8b7b179244d462251afa49e46bc8d3910aa49f0bbc138910aa3972c7c8e5516d8a7e45b47378c05249d) (q (ReplayFast.packedGroup 6 0x35b481e8c4498b32d7c5ae81ed18b23cdc5bc868d1ed140f66ed8bcb17922d7c5ae872114da3a3c81e8ecd209a33640cc85331ece302c5bc8bfb23a6069c7d5503d96be2d746c5818d014a315c7ed4c61a43611bc2758c61207a37b46e78ead1ebe08642fc8e2ea2bf316479b8b790d1a43428aaced31be2375489d8df798b635ac627517197c22f7c8b84c6d9bee31b2914ce011d5e353c5948d4b18320afc7a64c19920636ac6ef85e518323a22757ccff17f644da81ecb951b3a091a8decdcb162246f481e4e679b9640f28fdce6723f5428e6e590a2a1ff399c87f4c6b98d63aba943cdcb250d3b267649228a4433b2491051b59cce46d26f3cdcb0d5a379c8aa90229853372c61450ada15a457a7dacc5f1f69397662f8e5c9733372c5cc4f679b963d9a7edcdcb1fb540a673390289bab3b246ea4c0b9b96302a7b9cdcb1ee53dde6e58f769eeb372c7ba4fe19b963f827d7cdcb1f5d3da66e58f68a057317c8154fa99b963ea2701cdcb1c0540b662f902c9ba7374c8af4ded9b9637b2638cdcb18e136766278ab3157242ba5cacc4f156a2aec85752579d92313c62d8ed31be237549068c63227646248758d6b84e20bbc85750ed831a394a919d15f2466374a947d28f031a029487650e59ad643925cbcb2b165e430a6b5cc5b189e026c08890ae97ab316c6278b939356233c8574c3395562ab47c7526b989e316c0c0809b022244ec935520d9d92313c6ab8ed31be237549068c3321a145be7338c5b22de313a6e5cd091b9543de53490f69b97372c5c98c2517aa2dec6b38d6b1889372e6e585f91c5e373c5cb925714fe2e546ce8d511aaa1a9c6ac4dcb9b96432461e8e6722be30246038dcb2192466c6e992031c5a497c5c98b8d1aaa2f8c6ac8f6101b246d46798d09172e434c5ca8a7b1d3e30ec6f18e47204a258443d90450e52358c5ec8dbd1986457c7338dcb1bc62e4c5c68d5517c635647aa8e0d1ec203648da8c09180e43248cd8dd3240638b492f8e47204a25846848cf3172e434c5ca8a7b1d3e30ec43d90450e52358c5ec8dbd05aa182c8ff8681178648bc8118331108a38a25eccbd917aa332468181571e2d480e6aa8be31ec22a2c7aa8e0d2406372c61e90c89dbb30dc76e519d9c3246727aacdcb172e434c5ca8d5517c63d8453d8e9f1876497c3128bb721923d549598dcb17fa432492f8f55176e391c3058daf064e493c8af8daf064e372c5fe90c924be3d545cb90d3172a35545f18f6114f63a7c61d86252336374c6048c0724ce457c6d783271b962ff4864925f1eaa2edc6b28d5517c635648cd8dd31c8e34f48d7847d204946be73392571b9e38345078b93171a3a0c7a58d25235d499e71692670cee43d46929131256143d67238dcb21ea11f481250f58772391c7068dcb187a43d4812524fa0462114741847d20494ace6848da6a35f34fc91991af22752f8e8af8be32192372c30592b32046493c6e7919b1ba638345078c09180e443489d91a30a3a416c64e921ea21b497c676921e97c7457c8648dcb0c164acc811924f1b9e378c92f8ccd2336374c5798afb1606359489d8f5517fa2f2c6768be314ca240c886837b030630bc7b68aff160644ec57d8d651c1a302460392330cee26fc94b4affa09e069c7a5510da4be33b45f189031b9643247aa8e471d0611f481252b3a49e373c92f8dcb21924acc8868af3160644ec7aa8bfd108a33b463b8be3120544368af910d249e373c92f8dcb2192466c6e98e0d141e30246038aff24be33b490f4affa2762bfc67a921e98f32ff463c521f9b96432492f8f5517862e5c5ca86a7146a34247d3921e97c7372c864925f1eaa2f0c5cb8b951af22d8c800521f8e52410a959d15f221a493c6e78dcb2192466c6e98e0d141e30246038a2710ca4acc89d510d9cce493c6e7925f172e2e545c98b8d0d4e28d46a88fa721fa1c64886913b177e289c923524f972e495c53f8b951b3a1a9c6a8525f9d922e5c92f8dd524ae29fc5ca8d9d1aa235543538d58a54721148114e3399de38ca959cb0315fd497e6aa846f0c7e3d8275fc28b209d460e57b91829ec3434c5cb8b95146a2f6e8528d50a4cf3024603895b148a4682785c771253d35568af8dcb2192466c6e98d551812301c5cb8b951e1634b49338dcf24ae29fc6ce8d5117b638b47b08df1187a32c470683bb1812301c65d83191e463bc45a38d4b1a8e2cf4545908a9ec3372c8648e471ec22f748124f619b9643245e48f55172e499c6e7925714fe2e546ce8c3b04da3d8476c87291aea182c6df8bfd1d7d43d61dd80f710361c7430a8e951a3e43d27aace47054640927b0cb9724ce373c92b8a7f172a367461d826d17923d845d98807245a35e400a8f349ec3457c6048c071b9643248cd8dd317b638b45c692671b9e2e4c8818cb3172e495c53f8b951b3a30ec1368bc91e1634b47238e0d0776182c7b08dcb2192391c5ee90249ec336fc65d902510f6369c1dc8e191b5e35e41d18327002a11f47b08f4b0f8234fc7aa8eef08ba43d669d8fde9d7f2f6c5cb92671b9e495c53f8b951b3a30ec35c8ebf1a3a43d25edd0c924ce372c723902508c22f245cb8dcf24ae29fc5ca8d9d187635545ed8b9724ae29fc5ca8d9d08de35425edcdf104da33d443d90471b5e35e419380150d723d864038bc91d522ecc7b05267a2be) (ReplayFast.packedGroup 6 0x373c6318dd323b20eec612920d1c7243ac6fe8e2f1cba380476f8bcb1db60664947800d14ca40446d992a4a41b30945c38ea72436461c8f0917aa54b34d40ff8c270cee4a9474a8d3b241a3854634520d8cee2f845ef920ca02336ac70c8bfd176e33347a5904111aa0a746b281832021367675390311b3a3d748f0917a97330afc7d7522983fe0cc49144ea1a31221145fe8c5b159a2b249188bb718e210445e88bcd0bca1d3c8038dab1cf631dc7d781ff094a424c6138c3f1a0e3a8470451e99cda47a254bcdcf152d3a669188bb719da066474c4d7796f62d7c5ae8bd1179a24046bb82af0d1a2e628c3cc4f15662ae46ce8d952052461c6e74a9797aa2d6a70ac29910a63c926b3ce151acd47ee62d8c4f23f646d28a5cb7b229547de0cc8b7b0d1a3f52872d0e5189d48266278c5b24d63ecc816903104e248225caccad20ad3a9e7538c7108222e546e78c63189e47dc71c8e2f0bf208647af8a971c6a319454a8e5d21d6051c8f98dfd24622f3c5e88bb70c3a3d044a78ddb2312489254acb951b9e44ec9188bbf18e210445ca8dcf18c6313c8fb8e391c5e17e410c8f5f152e38d48f98dfd1ba64a3c923800d1b56489254bcab51d4e2e1c8158c6522f60c248f98ab51d4e2e1c8158c6522f62e546e78c63189e47dc71c8e2f0bf208647af8ead1bfa374c8ec87c715362a5c54a8a9918e2316c5f08bdf23fe359457d870b205a488476f8cb51cba43ac8c48e231b7e322c7c58b1b1a9e3a6c252815b24923b841b689a3204d48869188ab5189e3a9c5c38c5b205631948bd8b951b9e318c6e991ff1aca1c2c8168cf31a122edc8f991f71c7237f40cc8edb001a386482388d517fa4a3c7dc51ff956a3a9c5c3902b18ca45ec62d870b2462313c5ca8dcf23ee38e45e18c63156a3a9c5c3902b18ca45ec6fe8dd323b22f845ef91ff1cba44ec9479221184e45c489651ff98b62ad47538b87205631948bd89bf189e2e546e791f718c6374c8ec8a9515322f845ef91ff196a4a147118dbea3ff2e546e78c63189e47dc71c8dfd21d646249188ab51d4e2e1c5e1902b18ca45ec6e991d91576316c89d8a1d24420894613917123fe3f1a896d1ff22594a166459284a3e72e546e78c4f23ee47cc9188bc3172a373c6318c4f23ee38e455a8ea7170e40ac632917b1bfa38046e991d907762f845ef8e5d1c2a45a489d902d251e491c0068e191a123b2485a8ed9184e31a469a8677254a48328f9c84521d54836653920c98cb1ae463251699d4e2e1c6278ab5246233b4679926b205931965ca8dcf18c6313c8fb8e3918ca48c45e08ea71bfa2dec5fe9169184e07fc8db8c77064e35a43468f3898cb3a9c5c38b951b9e313c63291f69d4f313c5ca8dcf23ee38e46fe8c6315762ad461290291b2a3a9c8f98fff189e2e546e791f71c722ad455d90291b2a48c46128bc11bfa318c6e9928f1d02491a7ffd26d1f6649ac769d0eb23124912936cb7924622f04679885924da433a8f9c6b918493a9e7538c2523e6313c5ca8dcf23ee38e46318dfd1da6309c8b88dd323b22f845ef91ff1c4636fa8f9d1f31ac945a65ca8dcf18c6374c8ec8c4f23ee45c45f08bdf23fe388c6df51ff997647fa753cb951b9e318c62791f71c7237f46e9928f1a7e2e546e78c63189e47dc71c8dfd1da6309c6968e2f1ba647641dd8be117be3b7c65691711e4632ec896ce231b7d3b4e55a8c4f157640a46ca8b951b9e47dc7698fb3225a3a9c8b4926b21d544b66128b951b9e313c8fb8abb20523b4c7d9923119ea2ad46ca8bc1225a313c55a8abb205249146ca512da1d649ac7408ecc9da730949188859246233d46128bc103fe410c6bc8015188947de55d8ab523ee44b47694e15984a2e1c62d8b5f1b022d6470a52578a023c4c78684e3225312947ba4e15813624bc70a4e5d984a2e1c62d8b5f1b022d6428e82711c2b40ac8525231a4622d7c5ac8e15246230945c38b5f1b022d6431f90a520562acc55a846f09d6397270acdd520622e546ce8f5d15b245ea6b3cc25170e316c627902d1f6a1dc48bd520d9e46388c630ccbb1b7d48c635c923097ab313c8188bd51f6548c69188c6124193b4e8148d94a46338e46fe9231151a34247699189236e43ac6138b7b188a29b46ba8d671c2a303c8944ed39da6495c57e8ca9179238e49188993141e37f45468d0918e210447ff91551652353c67f8bfb1bee2a3471c8dfd22aa2ca46a78cff1cd537de87590c11bee415c6e78b531c5e2dec94e8c590bf249d46fd8219242e34bc7af8ef70b3638227ffcbc91a122f845ef8bfd188a00540f68fff1bb637cc63b515595fa32a456f8a8d1c7237f47009231196a352c62491551a6a405459e8b3b1dad40565468e391bfa38046a58c4924622f845ef8b7b188a29b46ba8d671c2a34bc58f8f99197e388c6df4ed79dae457e54c8a951f153b5e71c923115be30cc0b58c5d17c22f7c1238a8b2116388c6df51559792316415f8ddb1e9947f65e48bfd23f9495e5e48e391bfa3b4c68d8d09189e2f845ef8dd524ae45548188bd521d63ecc76b8c5922be40546ed87211be631dc7a68bfb057e3f8276bccf706622f248af8ed7002a49fc8684ed39a123b4c6f68c5f1a12336262fcedf1c5e373c8188f5d1b3a2e545af8b591eb537b66f88cd9227546de70087f30eee46da66ccbc918b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42b473384111bba378c2fc8e2f1b9e32a457e8dd324722b6a6b5cc25219205ac71291df215a399c2088ddd1bc617e47178dcf19522bf46468dd31ad630946ab816b1c4a477c7fa8f931bfa42b473384111bba378c2fc8e2f1b9e40c42378a3519522bf46e9901f12323acc41e853f18ea2ac470291590aea3df459c8d451ca626ac7d990eb22da39bc82b8cbb06322d447834f7d984a05ac712846f146a355c8ef90ad1cce10446ee8de30bf238bc6e78c75156238148ac8b91171e33147fa8f932062374c80f89171c4e39242718b1b197e3df456689ab1f363ecc926916c9efb05ac7128dfd19522bf48ef8dd31d6620f482d90551a7e45b468c89f50b623df26b5d0231ad62b6a875c27919fe33dc19892a69c5738945ee8dfc98eb30940b58e2508de28d48ef8dd31d6620f4818910f215e2e2c5c49001120631d4612816b1c4a11bc51a914710da32a457e91df1ba63acc41e8ad3119e415c854916d19ee0cc468490ce98eb4a2473d8e26a133309471290ad1cce10446ee91a51ca149f65c88b8f24f939de8578a7e952f43246b2816b1c4a2c746468dbf17ba37f28efd0c91622455e64691571bf9316e6408c9a96bb30147138dd2961f2c245878520966346f4596cb2d16624682635cbfb031a2f1c63b511d9f4235d4690882a9c8f391c614911d1622309c8628e669afb1eac6418e3e985343245ee8dbf18523534646502586f603a47a74b779d123c042668cdb1b61349e5dc847d1f5e2fec0c68f4a975b356487e83290456308a930cac524c142ee3b690baa1d32cac59690e89c2f09b45dd8e169d83343469c8ec09dc71db45d68ee2a44b2ef41bd9224a55b32ec0e592ac9e172a7c78551e395f2478a865caa718f6432a8a1ccf31782450a929ced124a545065609140a13b2c9c84e509f955a427a84acb27212942265939088a1372ab484d4b85970a3094693509197064242690cb771a4140fe5868b25207d37f67238dfd204932366fe860aa4d333ac934520b9c5e482a8f7cbc123dd3abe3bb8eaea40b2edc9024fb9978e3ee28d5d1ab1ac93a365e08e8ca2972eec8a551f7977247da878cbbb21e147f635c91fca3d734048f54e4f977a393a8b2ccc722c92f4e5508bd2a42b33a490a514d898a45327eacbc51fa9372e6e58c8c9aff2f0c6bf4f0b99063c2a5f0cbc51d994a7e641929ea38b10d48e25145976e45126c2cbc11b0944f657c913c9b8711c46e1528fa51e1c22923cbbf248d48de5dc9236a5371ddc94d50a997c242a285ccbbf21712f865f08a7ea1f7394487d51e59ca24792904c7f313ea16c47a78dad1d1140a67ae90292055306660c8f4ca49b0be419884e30bca49328f6d1ed1e1d46e68dc8d5699b32e045c18c30a223331c2179110a383380c8e08c28a463380c3058d4f1bf92e9e6bb917d1c5e37c26bbcab11c5e37c472f4e479c8e432661290c896bf32b40d58d4296b33bfc65b4be19f662acc55c902d20532e1c814515d976e339c8ae4c25984a2f845fe8b5919f22d7c6bb8b5919f62e9c61292311782336442c8c450e42373462b8e0f0d1a0afc03680a099b32d6467c8cd9184a48246be8c6a96bf2d6467c8c2524622d7c5ae8c5b1f5221648ef4b5999b230945ac8b87152e2d645c38bfd17c230945bd9231178234346668b5f19e621646228e7714da07b46ba8fa51f56376c14c868d1afa426414e90911ea2303c82f8cc918ea108c7154a97a41235f4635cc6b21d62a5a5accbe1184a2dec9188b5f16ba2d6462d8cf310b2311473b8721002a3f2c7ed8c6f0532331c93690771885316e66c8c5b189e43445ad8bd51b9e49ac9259244a4d731ac93582ef20523eca5adccd922762d6c6e78a8d1c7243947698dfca1a3313c66c90d1236a373c8b7913a99b330949188bc116be2d7466c9231184a2f047408d8b248d336666c885923f648c45f08c2516f62f045e88be1184a07b46b6903c97a31a3479c51fba1a247ec6e78c6b144e491c7d4871899b32f8466c8c2497c31ae46124c6b97c231aa612cc2524622f445e68bb71b3a373c5fe8d67108a45ec6798f45184a48c45db8d9d1b9e359c422917b170e3a9c63191bf1bfa38e48c391e098c7359c9188bb722f633cc6ce8dcf108a318c6e991d905aa30945c38b5f1b022d648529185243640ac2fc8e39043237f47af91891d423a649148c709e8b44ec76d8199144e398c00687191ada3ebc8038dab201a2454252909918ee3d1461f8ba917422e7c70782770922364a8dfcc63237e462492b8c7106b2171c1b68c6d1d31495e8c4923119e648a274cc5c706da3c4a8bdcd671b3a373c6128c5b16be36045ac917b108a2ff49188ced1d32289c731871914ca35b471e8faf1ffa245492b84a525023d1494d84b91ea545ee89d917b086a26ac7da90a4a2f730945c38c5b189e40ac816860522f531c66388c631c7238bc2fc82191bfa309c8b88cad1ebe3ab46e991d90776409c0109241241a3122920cc631ba647641dd8c711c7237f47178e01184e17e46a5821903563d7c75691712481483601392349acf36746e78be11ace36746e78bfd18c6374c8ec83bb24622edc6128b8719e648348fa8e3921d637f47178e5d1c023b7c76d8199251e49c453283271b664a9463b51f5984a2e1c753921b230e47848bd4d679ace31ae63590eb23e948369188cf31b3a) (ReplayFast.packedGroup 6 0x385c6f84a9d953a35628f5cc251b9e40c47d98fb1215231448178a9d23ca37c47268d5895b743247ce90d915f230640b58e2523be42b448b8e491ba6389c6b58c8d1d66407c65a8adb184a4324562816b1c4a35ac60c91df215a399c2088ddd1bc617e47178f9d183a374c7138dcf20623234138843520460be46fe85b108c227d48f590c9184a05ac71291df1ba6389c7ce8c8d04e2408c17c8435158a2ac46b58c19215a399c2088ddd1bc617e47178c1d1b9e40c419385cd120636bc6ef8e8906623ecc88191331ab245646f88bc916c547ae9518bb11e9a1f048f58d5895b7370c55090231c162b6c64a8c931f362bbc7c34dc39c4a11846fe4aa1984a2b140b58e25215a399c2088ddd1bc617e47178aa1184a432417c8ac502d638948568e67082237746f185f91c5e30746468af517622fe46df8c8b057e37f42d88dc321d23acc03581671a4a1f046ac8a9f1d6a205477350e99e9a0c9c4818daf1bbe45147448df1066243a2550cdfd184a0be460e8dcf0b6227d495183270b9a240c6d78ddf1d120cc47d89103205e45646f88bc316c543a68178fb09b8730746e7903123d7355c7d991b9205e49346f88e1922894a8e5de8f4a95db21648fe4f9da1b22be40b58e2523be42b448b8e491ba63acc41e853f1fea059c65a916d1cde44f46568cb91616426c82b8ad31b362b245668c9b15da3e726cdcc2502d638948568e67082237746f185f91c5e373c84c89171cee3f1286cc16b1c4a477c85689171c92374c29f8ff51aca2c7c86c8c252192366c7af8d65183205ac71291df215a245c7248e67082237746f185f91c5e373c8188c8d02ce3edc7e092a31a5a47ac6e191d51676408c3a08e09130e43a46be8c852151370e61290c902d638948ef90ad122e39246b28d9b1ebe4a8c8f58d2d1832399c2088ddd1bc617e47178dcf191a3acc4008ff51b8638243a0893b2046365c22886a91dee3bb4250827121ad43668b68e6f195a32e486c87e9154214b48468f92a17b34d40b58e2523be374c7598c8b1f1a2bcc5fe925518ed2a860b58e2523be407c48c8ff51e46206c7c951eba19205ac7128c8d215a399c20891df1ba63fd41988157204638247058dc2a54730940b58e251ad630648568e67082237746f185f91c5e373c81892a31aae3ecc8178df1176e47aa951cc2502d638948568d651832399c2088ddd1bc617e47178dcf206235ac9518aa515422a9c5658d59215237c45e091eaa54705ac71291df215a245c7248d65163e3acc84c90871ad6059c65a92a315e63ad464490bd15954a8e612816b1c4a35ac60c8c1d23be374c71392a317fa1fcc0ff82bf1e960c9c2e689031b5e377c8a28f011a023eb285ecbb71be14a8e60c8d6b1be240bc8f58fb0959728d493e91e5220947ae8648d6502d638948ef90ad122e39246e98e27191a2ff43f982bf23d636fc65f8dfd15964a8c63a51eb8a9247ac6d68f4a983b33dc67a8fb11be240ba6cdcc2502d638948ef90ad122e39246b28b1f1d6642648438c191ba6389c6b58cb5150e367c7108de124f2483c61c90fd176e32245528c3b1f1a18945818d9b1ab21ca460e8d611f513066864816b1c4a477c85689171c92323454b8c19197e38ac6df4c1982d638948ef90ad122e39247598c1918f642f463d8cab02d638948ef8eb3107a059c48b8cb5216e48ac84d8b3f19362bac7c350bd9aca19045538f86983330940b590991c4a42b473384111bba3acc41e901f183239e485e4c19a19230940b58e251d6620f465591df1ba642b448b8e491c4e323484c8e670822059c65a8d651596408c60c905520ba2b948b68aad1f8a2a0c63f8c7d146a37fc7af8e090e823df2541c167155a21140b58e2517fa407c64d90890ace2a0c612816b1c4a42b47338411203e18bc69687411df631fc63e8e09146a3d7c6ff4a8398ea37f254bcc2502d6426471290ad1cce10446ee901f119e26ac85ecf81217a29fa556caab155a326a73bcab91ced306665a81671956306454b816b213238948ef8fef1fea3e4c6458c9b155605443148a82983305ac84c90ad203e245c5569089040e3f1254bcc8918fa326a565cb1f02d638948ef8dd31fea382c3548f9c9efb21145fe8e251bfa31d623092089ad73094864816b1c4a32348568e67082237748ef8dd31d6620f457e8ca908de28d46f185f91c5e373c6fe8d6b21f6479493e8c7520463df4944905b1c4e34fc8b685b108c22b2c482910295970cc474487271b5639ea7becc25219205ac7128c8d18ea408c2378d6b24fa28d48f28dfd23be42b473384111bba378c2fc8e2f1b9e374c759883d0a7e37146ac8f7d159626ac8818a97219230942378a351ad647940b58e2523be42b473384111bba378c2fc8e2f1b9e49f47be89ab22062b346e28d59191a31d48118ff51f2637f46e9853f203e30146a38b1b197e3e6c69f916d06622f243e0846118312a5e7138e53152e2d7c7378cf706622f243e084611d5d2a5e57e8adf02d642647598167196a421c54b8eb49efb43246128d6b02d64264712846f24fa477c8568e67082237746f185f91c5e373c51a91e51b8a35646468c75204629fc6fe903119522bf46e98eb3107a245c7e28ad3119e415c8548d3f22da33dc1988bc90f8211847578e53183327d460c4c75984a11bc6b5927d146a47940b58e2523be)) (q (ReplayFast.packedGroup 6 0x5ac71291df1ba6306459c8e53215a399c2088ddd1bc617e47178d6b191a407c48c8eb3107a14fc7f789171a6a370c8b68e6f195a2c2c82e8ae71606130c5a88d9b1e0e3b0c74a8cbb1f0a34b46df89ef0722408c6f88d77126e40bc9438eb49feb43240b58e2523be374c60c8b391ca62ecc6018d65191a407c48c8eb3107a14fc7fa8167122e32d454b8ecf204612948c98d35126e370c422916d1cde32b49378b5113d2415c84d8f9315d22b9465d908d19360f2c5348ac91e65464e864816b1c4a3234767902323be374c60c8b391ca624dc864816b1c4a477c6e98c191672394c6468ecf204612946019193184a43248f58ac9176635945538ab302d614fc71291df1ba635ac8568e67082237746f185f91c5e306459c8e53152e323476790231c6e39bc656916d094a3acc84c9087203e24640b38cb5193e34146df8c8b163a326c84489e91e0e3bbc42290bd1a5a45428c9d0930b9a21145de8c76a4df3c1c74a8c9f1a5a49ba8f5d0c9184a05ac29f8e2523be374c6b590ad1cce10446ee8de30bf238bc60c8b391ca62a5c6468ecf204638dc7378cad22da1294601901f12323acc41e8d9b15a6415c5798937108a31dc2e68dab2126179464f8d051e1a36fc696881b1e453b3e17782711b3538de60e8cff180609e425292990e5221e42ba8f031e020cc44348fb1205e37c48a2915d1c6d2ece61290c902d638948ef8dd318322ce472990ad1cce10446ee8de30bf238bc6e790311ad63234759883d0a7e245c5af8e6f19fe2ecc69f91d520462fec6e18ecf1b362b1c73c8c1d23d612ac8c990e905d60cc46ca8ba71e0235646ef88590f823b2a8f5d0c9184a05ac7128d6b0a7e477c6e98c191d6620f45af8e6f215a399c2088ddd1bc617e47178ecf1b3639e460e8bb31b86323448b91d5204634fc59c8e5319fe2be40358d4523d630948648ecf02d638948ef8dd318322ce47298bb317f6323448b90ad23aa408c69f853f1d6620f45af8e6f19fe399c2088ddd1bc617e439385751c32424c175920b22f947ae780833121d22fec6e790311f6231448f5902f05d645ac6f892991a4a2f0c8c74ecfa19230940b5853f1c4a477c6e98c191d6620f45af8e6f1766370c59c8e5317f6323448b90ad23aa408c69f8cff02462be473384111bba378c2fc8e2f1b9e40c46b58fef158a3b3c61290c915622acc0b5853f1c4a477c6e98c191d6620f45af8e6f1766370c6468917215a47548118d3f1672394c67f8e67082237746f185f91c5e373c8188d6b135610d460e919d17222e3c86c8fb32266356487e8df117821f0461d912b24b93b3e6a2927b193a324c7678a9f1f0a34bc94c85751e020cc47d991030d4e49f2767cc2502d6370c71290ad1cce10446ee8de30bf238bc6e7919d17222e3c86c8dcf20623ecc7d88d5921fa40bc5e487c1187637c47678b62a4bb49745b14bb382d614fc71291df1ba63064759883d16be39bc0918af91a8644f482c8c9d19562ecc61290c915f230640918eb3107a41646a18cab193a05ac71291df1ba62ce4729853f16be39bc67f90ad1cce10446ee8de30bf238bc6b58c8d15620bbc255902304f2370c874919306620bac780917d0e4e38649054bb39b863094864816b1c4a477c6e98c191672394c6468d9b04e2408c13c8435156633fc8568e67082237746f185f91c5e373c8188d6b233a2e445c790d91f6644cc6ac90fd1b8237c45e08c3b1b4a44ac5b184c503461ca470c8d791d1a1c9c00a8bb31e024aac3459092a1b330945c78b9106623c043938007198a376428a8d09196d46765628d772372440c6ac8331233a450a8c5cdcf20623ecc7d88c511ab240bc8c591e4a327309413c8cff1c4a42b473384111bba378c2fc8e2f1b8643a494d83312325306661290c902d638948ef90ad1cce10446ee8de30bf238bc6b58c8d1ba63acc41e8917196a389c7248c1921b22be47ce8c1d15b634bc59f913d0fe6370c86790c902d6370c7128c8d159a03745509022a19f366c8d382ef095643a48118331219e3564556917d23ca2de43b6907a955b38bc6e08df11b4a450c0968e190e4e3a22867cc251c5e373c6ab910f205e37046f88da5025a3a243938007228e376449590ce95b730948648adb1b3605ac71291df215a399c2088ddd1bc617e47178d6b18323e7460e8dd31c4e32343f98dc3155a0bbc255902321d20cc45de82bf1bfa16c474487271c3236ac8a28f4d1be21f045754aada19230940b58f9d1b8638948ef8dd31c4e3acc41e90ad122e436456d8d9b1ad6306473384111bba378c2fc8e2f183a373c8188c8d234e47548118aad184a43240b58e25191a245c8ef90ad1b363acc41e90d9234e47548118af911c641547ce8dd31c4e35ac60c8e67082237746f185f91c5e47ac1988dfd184a370c3f98e25215a399c2088ddd1bc617e48ef8dd30a7e16c44fa8e890e4e15d470c8dab25462ec47a687c1241640bc6a98d57153a28d2556caad184a43240b58e25191a245c8ef90ad1d6620f486c91a723aa408c57c88e320aa3e746e18dd31c4e1fcc73384111bba378c2fc806b0a7e0cc45de82bf1bfa16c474487271c3236ac9058f4d205e34943e08d5722d63562556cfb31f62314481791e51be22f0c5b18daf064e39ea575d02f1d6b355c6ac50e99b9e40c47d98fb118a2356481791e516f2) (ReplayFast.packedGroup 6 0x417e6129039082237746f185f91c5e373c8188f5d1ab249ec5a5912f97223e968528c3a9f430bbc8d34f85984a40e42088ddd20422dec8008de30bf238948ef8dd30a7e2ff435c8f85064e17346d58daf1ad2327c7cf8fa11aea3e946a9920b225e417c7c283271ad217347d08d750d722ff45bd9251242e163c7c285cd1f3e38ac67e52519202348405d8d091b05417e8788d211202172c287905ea42f30948648e2523be374c92a902120023e146d583271ad2327c2e68f9f1f4235d429f8d53207210446ee8de30bf236bc905912f1ca6351c2f286b917fa2dec64687310b96347469088fd1e8e34b490b92510e8236fc737916d19762c6c40d8d431e45485e7158cfc9a87425c3aa512fa1921ae45fe8b7b1c4a32348ef8dd316ba44bc61290390822377435c8bfd16f63d7c6b28e2523be378c2fc8e2f1b9e374c70592391a863fdc05a90f11c6a485c69087dd2542172a897d02324aa129483f87311a0a341c67e50f18d722dec8784f85984a432481c84111bba408435c8bfd16f62eec8008d6515f23d7c71291df1bc617e47178dcf191a374c7c290231c1644bc6129039082237746f185f91c5e373c8dc91590d1a29b46848d82a25f306491c923516ba44bc0918d2f181e199c82c92251c123fdc90b859b016a3bb2897cc251c4a477c81c84111bba378c2fc8e2f1b9e48e48828dd31c16359457c853f16ba048c82c883d1fee406c05a912f195a482c737929b0e5144be6128e2523be2d7481c84111bba2ff47af8de30bf238bc6e78dd30a7e44bc8648bfd1c4a32348ef8dd30a7e3e846ba929b0e62172c7378d210cee44c469a8be718c23c8a897c575225e34b44d986770b36440c7378e091b86340c3bb8f88a25f3d7c81c8411225e44c471a9217252948d671291df1ba6382c29f8e53057e3a0c6e18e6f195a416c91a901b107948d671291df1ba614fc7298d47057e3a0c69a8dc31cde19dc91a512f9c4a477c6e9853f1a6a370c7378f2315b332ec6cd5021984a2a1c6cf8e451ce53e163e08e2523be374c92a8bbb17fa3d4423e8dfca00330948648d6515f238948ef9039082237746f185f91c5e373c8188f5d191a374c29f8b8b17122b145c391e5228e30ec8008fa71ad637fc6ab83970bca0054481872911c640bc69c8bfd24163e1469a8dc31cde45b482b8161067e20f47fb9021203602d456c90a50d7244bc81c84110d722df479790f1242d3cbe8648e250d722e1c64691df1ba6408c79792550fc239ec6919198a25f44bc71291df215a0bbc33b8eed1dfa3c8c5a18ff2a25f408c92a87e11cf644bc8cc4ad9984a40e42088ddd1bc617e47178dcf17122a5c8188f5d21322b627c2cc25207210446ee8b8b1712378c2fc8e2f1b9e400461d8a9720623d7484c8f850d722b648524f85920638947278dfc9d872e2c5c48fe8993f30945c88b8f1fd1316e89e8da49f771ddc7dd501f9c4a477c6e980a521d944de2c78e329deb320413891b0a38335348e05157a2ae43226a6d0c91a9a455a6cdd0c91c4a38ac6468dbe9bcb30945998b111c5e47046f24f879b5639ea6cad02b18a2365448289ed1ca2494a801c9ed24a540e671290ad1ccd3abe8178d571f6220bc6ac50f99be240bc6ab8d7723ca45f2854d0311f663ec4854927d21f13b3e62890cb9f66479254bcab3157235aa6f2cde50bf13fbe38491df1ba52c2e6128ebaa2e745cc8645287984a378a93dd1b91ab138de7118d4d1c052d2e5c78b891ba337448dc4bb3965e2ce47298dd29d6b30944228bfd126e129483f8dab20263ace63b8be923a535de6f88d77205e2e445c78d571ce535ae85791e5189a381460ccb91171e39ca7c6cdf122f9449e51a90af24fa47948935087a10e3e327facc2521923fd40b58e2523be374c60c8b391ca6300c8568e67082237746f185f91c5e35ac6468eb3107a245c75a8bb31a7e47548b68b4b204633fc2528e37108a424c93d85cd250d2ece61290c91d6a3fd40b58e2523be374c60c8b391ca62ecc60190ad1cce10446ee8de30bf235ac6468eb3107a14fc0b38917196a2c2c8648eb51fea2ecc6b28c1902d638946468eb3107a3fbc54b9023219632746498ecf184a05ac71291df1ba62ce4729877719fe300c5798eaf086e181c94d90830b9a15d481c8f4b1e062fc48014eaf95e62b9c0b58e2523be374c59c8e530eee33fc759880118ee3abc2e68d2d212634bc88c8f871b353b3e82c84c31b362a9c76750cb984a43240b58e25191a2a5c81191df1ba6306459c8e530eee33fc75a8ff51766300c6b290ad1cce10446ee8de30bf238bc6b58eb3100220f482d905d15e6130c5a98d9b219627bc60e8ef51dd634b46929136961739bc6568b0b203e41745728af3098616ac5a98d9b2136316c6b2880113de14b477a4c5ba046129449b884518ee17349379093146a327c62d501fa1923ad47fa816b1c4a477c6e98c191672394c5d98c031aca323480f89191d6620f48568fef122e32b4585905d15ce2bcc2618b511b363c1c7618c9f1f0a34bc4f79023126e2114849918ea4df38bc19385cd1b5e354c6e08df1232745746d24ecf93de3e1254bcc2502d638948ef8dd318322ce472987771d6a3fd460190ad1cce10446ee8de30bf238bc6b58eb3107a129471b8845253632ac2e6905b250f2bcc63b4eb5984a43247fa8bb31aca))) (q (q (ReplayFast.packedGroup 6 0x382466083af190a34da7edd001146a29ec6f08fdb242e3562554ccc7155248627edd001146a3f6c800846f14693f6e9078d6101b249e285ccc25207210446ee8de321723aec7388b9b1fb5445e5db892b222d33a667491ba9fb7400451a8fdb24a240047fa8c611ab149462378c529fb7400451a80d924f131868008a3514f6485a7facb7b1c75357e13682a31b06357c91650b9a1722b1c7fa8c611fb6494471291df1ba63a5c85c8ac718c214fc71291df1ba63f6c737916d195a32d48008a35191229ec6b29099215a2d7c0b084ff107a3f1480d8c81193632ec6cd4e979c4e01b474b52518a7e38948ef8dd31cde32b48b68cb5200228d46448a7b1aca42648568ce719e649440b084ff107a426c7e2901b16ba320464d8cbb1b354946612853f1c4a477c6e98e6f195a45b457c9039082237746f185f9227a416c6d28dc12265426e29f8e2523be374c7378d471972400451a833f1b362c6c5458ee89937326c78389e921353a5e7fa8e2523be374c74b8e19074621b46d783b92002189422492511256145465b911f1fb23f7461a8cc9102e3bfc2718037024a394c6019080a4a3373472b853f1c4a477c6e98e6f195a45b47fa8bb7200218946b28af9196a11245638a35191229ec84c90ad1b3637f465d925102c20cfc27f883d1f8a406c5518c811e0e326c84d89e91c4e39240e18b1b0c1a2b845785251984a14fc71291df1ba639bc656916d1aca2be45639001207210446ee8de30bf244f45af905b1c4e44cc6e08da507ea494274bcbb7200218946849046a4a3273c7924fdba1723fd48008fdb176e33d45b183b91b9a18942248e2523be374c91a8bab17f6392c72952359f7640047ed8bb719ea2d8c6d783271c4a3d2c23e8dfc98c342e47fa8bb7200238948ef8dd30a7e34d45fe91c91cde44246d783271f763d2c23e8dfc9f7738948ef8fbb1ba5472640d8d9aa5571f049554ff59fea400451a8ac7239244948178c611a6a48d48008a3514f6485a91acd59246a03647d84ff5984a400451a9039082237746f185f91c5e3fd46ab902f08de37c27facc25200228d453d9039082237746f185f91c5e3fd47108f5f08de37c4629902f24a232746558ca11f6236948dd92171ab149465639125205e30948008a3519022a8c6b28af9089240e42088ddd1bc617e471291df1ba614fc68480d90d4e3ec46ac8bbb16f63cd48a68721002a07b46968e5718de376c92892151b4a0f9489e883d20363a5c56c8e6e9feb359457c8ff52002112451a8a7b16ae363c9078dc11952400c8c18eab175a40bc7d88db71a12344c5dd8b7b0a2a33a41bb90bb1e6948d686486b916f62ff45de8d6515f240042248e25191a477c6e9876d1dc63cdc8fe81ed24aa376c8118e8304e248d43779134a393309481c84111bba378c2fc8e2f239237c2630cc25207210446ee8de30bf238bc6ab902f239237c28ddc37f06ee14545dd8b7b0eda42ec8a5512197762dec8a64ad995b23c8a74bd0c9207210447128c8d0662055c8118e0904e20cb474b521586ee46046699214a17742ec3908cd32241472634b8d9aa17330948008b5516ae3d9c70c9039082237746f185f91c5e373c51a90b9174e18945db921901b2440a85cc46f1469400661290390822377480090b92392309485c91bb226240e42088ddd1bc617e47178dcf152e31846688e251a85318680190f8a3933aec5cd8dc11b4730648824cd1984a38948ef8dd319a2394c81c84111bba378c2fc8e2f1b4643e467691c89b47309485c91bb226240e42088ddd1bc617e47178dcf152e400a670c6b91c9d334661290b9237644c481c84111bba378c2fc8e2f1b9e2a5c668900321f136866678da099a338946fe82a319a147265fe901f1cc133466768c031772407c66891c9209d3346668800ca39335943f783d723923d2a7edce2512c237f2668d01f17fa2ee47128dab1e9611f46fe4e6197720afc8a48e611e95368638c8da117072dfc5c18ce2a37738945dc91df1ba646ec8198cef217229941d58c6f19a22dc47ed8b7f170234246214cd194ca31bc6778cd116fe2e046848c42a37746ec8768dba99a33094006871917722f2c6628b7519a233845fe8faa99a330947129039082237745dc800d198a2dd46fe8b73201a378c2fc8e2f19a214cc0e1860d12a643e46129039082237746f185f91c5e373c54b90311eba42647ad4cd1984a38945e58bb9001a33145ba8dfd16e61c648198cef23be374c7298c031f5633446d18a6518de31845328ff918de3e2483b90749f1334246214c619a123c226d1ca651b6600348068bb905161ba46d18c4aa06730948ac87191db542e66129039082237746f185f91c5e42e487c8b891b9e2a5c8188f5d21323d6a86fcb8719de331c91b90dea173309481c84111bba40048f28b9b17162e246da83b9217238944a98dfca173342485c4c37980230dc8195131984a40e42088ddd1bc617e47178dcf2062440c7d98c18a007309481c84111bba378c2fc8e2f1b9e40c47ae9099120a400a761cc251d854a86817910520bf355c8f24f85886a35aa800cc25207210446ee8de30bf238bc6e78a9720023e1490b905e9a870a8c6fe5217984a40e42088ddd1bc617e47178dcf20623d7484c85d10d4e494a928d0c91c4a32348ef8dd31a7e382c8b69023177a2ff44228dc318ed) (ReplayFast.packedGroup 6 0x2d1c6498ca7196632c44548e131c8640fc7e0870f20ce2b14542847d1b9e375463482a3108a4812542d031220642a47d98c191a121a9c22e8a3f0892085c6ac8a85002a4aaa85fce371bf9319e6338c8518fe42fa6b8c9b5108a39ec6b88f46969b34142529092969f40e48e08b11255a391c7118dd3218a380a53bca77205e355c5654bdb946a2e445c78bdaa16f44c450790b69d7b32841038ebc95532df43f08aa8991f48b4648ce251a8530de0448c369e9f33b48a48d5b22893efe7108d8e95ab3bb456a8ef6a1c72f147664b5d9e02304478e50ad9c4a477c6e99001215a2d748718fbe9cef40e42088ddd1bc617e47178dcf156639da7a6cf4d17623d3a69cca8924a548de7478d73977635ca865d039082237746f185f91c5e373c81890caa2db31bc90a4d738eda201c5bc8f349dd333d48a24db19f46358c6d84f9b8a7e38948ef8dd317662d746a38cb920022c7c8e48a450d523e6c7748d9a976747248008bb30eaa35cc6cd4bb39c4a32348ef8dd3176645b491b8d392262472480090990cee11444ad8b471d2a32446478cb1169e2d343528d9b163a072c84b90a106e612fc4ee87070c2a3bdc5499063013a25ec8438ee10b463cc25d9d02324aa45b491b8e25176647248ef8dd3108a3acc5a38c9d1c0e2f1c92c800d1b5631ac8e98be91bf9381e8e49237168e32c48b68bb3207210446ee92a11d76381c6294eb3976612944228c031a5a12d481c84111c4a477c6e98f0d0a021d3c71e8d072126382466e8f5f24b236e28b6d2371c4a2ecc60191c91a7a400464691df1ba645b46568f07168e2d4469686771b3637f48118b1d0396425c92a8845094a13fc82b8af31e1a17946d58eb2a46f32ec6cd50ed87222f0c63b4e079786400451a856b17f6472471291df16ba40e42088ddd1bc632346e98c95193a32cc6538d9b163a425c8508dfd097e288427a82a31a122d8c70c8daf10da0c9c8f88d3f203e495474a8db91d7639c481186a51ebe370493c8db708a2365c70386c5031e32da8f8c2a3178611f47a54d73963a35ca950d0390822377475d8b9b25412d1e7918b471de1341e68388c9212535ce65d81cb212d44c67079000a1933aec6294e07a05e355c565903908223d7c7038e08a34b30948d24a81984a2a026ffcc251bfd30ae61590c8973730945cd4ebb984a3aea8b1cc2522c539366128e4c9c8b30947224e5b984a396a908cc2524213a8e6128ea2a2b330948ac5153984a454a8a3cc25228d3fa66128fe89b6b30946da5023a04643226f1cc251bc53dbe6128f6e9cd330947344fad984a3eb2809cc2520253d8e6128f629b7f36fc8644cc5984a33127d3cc251f4d38866128e209b7330946dc4e079516400455284ef0a42381c3ee859b1ded3c666648edd011223d478c52a19b82306495050cba19644c27edcc032125485e0cc904ca173363c6e09124a003400485c846f146942e661290b9242e40e42088ddd19da400451a8de30bf238bc6f88cef205e03647d85217984a485c0068e191d1e3f6c85c8bb9200228d481c84111bba378c2fc8e2f1a1246cc6f8902f1aae1a9c8a58d58a42f309490b90b91fb6400451a9039082237746f185f91c5e373c8188d7323e240043538a34a3e3356406c8fb2a42f309485c8fdb200240e42088ddd1bc617e47178e5b1be234248008a35205e355c85c8a7b23ee485c6ac4fdb984a43247129039082237746f185f91c5e32347ed8e2123e242e45dc900119da18948768e191a12411a876d0b920022d5c5aa8f67203e40040068b7d0c4a42e46768ccd17722f2c6b29149209e15048518d09208d47c65d38df118a640bc72f8d5723e2408c8768c25207210446ee8b7d1ebe42e45dc9001146a35946f185f91c4a477c6e9853f18fa37e40888807246e400440390b916fa2ee40068e8f1a123cd291bd2372222369466d8c9d19e2159c4028e6f01463bec22d879120323f047728fb7100238d43728f3914da45848478e091a5e10bc65e8ef31a8e40fc522911aa22342e471291df24b2374a876cfb11c4a43b4006871923be374c8888e531b5642e48008a3514f639f435c92171ab143b685c8bb91c4a477c6e98dbb1d2643b28f8cd5716fa42e45dc90011c4a477c6e987e123e23ec46fc880706863ce453681ed211e35b466d91e91d9947c685c8bb91c4a477c6e98cef198e47c484785330e32394c2938ecc9fb7363c6e08fdb2209338e8488ce2a173309485c8c211c42400451a8e4508de483c88a8d591ac203646ae4c21984a432485c9039082237746f18e25191a3f6c7388c21204638ac71291df1ba637f43f08b7d177a2ff492a884508fa3d442e68f9f1aea1cc48b08cfc984330945628e2523be374c7058d65207210446ee8f5f170e400451a8a7b213242b46108e2523be374c7058d65200228d417791a709fe3edc66091bb1c4a477c6e9853f18c248d433b9250a46b38948ef8dd31c1614fc80d92351cdd46ee8dd902f1aae3a5c6ac8bbb01b234da610ce5f18423ef456191bb09fe02045db92911982485c69b4e97a00228d453d92169a6f355c6ac88071a6d318671291df1ba614fc8e492519cde48d65fe9234a03720f480d8cad1e4632ec6cd51bb984a40e42088ddd1bc617e4717846f1be134de6ab8fb122ca3562660d039082238948ef8dd30a7e34bc21789a71a8e)) (q (ReplayFast.packedGroup 6 0x3c648548eaf19e237946e78a9720623d7455a925314ee37045628b11238210446ee8de30bf2366c35e8b271646241439d8d77214e2c2c7a38be1001a38648208d132426369465291f899472b5c75d8cab135649cc73a8ae51a5a416c69f8ca31e8e33d4567915c994736941d48a9195223c12909c28b24252c2e6f28dcf20623d745ed927aa3f30ea47824acf9c3236bc5674e439bca373c8188f5d157605449294f19a0c63d7c6f28dcf20623d7458891c10822366c32a82d516462c945908f191a5a018419881571b2e30ac7048ef31c860cb41d78a35224e2a5c6f74f199a1233dc78c91f9198e3c226f7cabb0942494c1e38deea0f7331c3b68f08a3f3342458891c10822418c67b8f1923f230ac0ca8b7d1ebe366c16a8b251642458483d8e091a5e166c7794acf8e4e2b3a78cccf7162247042088ddd1bc617e46f28dcf1b363c645858d572372443c8178b071b8237c456b8adf1d5e49cc6518da510a618648248a6518de342465b4b0b961649f460c91210d4e356256bcde5162247042088ddd1b8237c456b8eba97cb2fbc5f68fd896173c6467b8b11238210446ee8de30bf244145d38dc115ae2c2c7578be516aa2d5c7d4871921c62eb25f2cf19162247042088ddd1bc617e45d391051b822f947638d5895af2b7c5888d9b196a32a49394ec7975a08ac1948ed097cb3abc67b8b11238210446ee8de30bf22f147668a651c7a36cc6ef8be515be394453f8de51b9e40c47ae8b111b361af45938b23194649cc5838d6b1d8e2b5c782889108de494a763cca31ca229fc6f28dcf20623d745888d9b0d7a2c9c5918ec7112211bc9294be59b4a2b3c5f28cff206a25247ba4be594ca377c7578bcb254e45cc5f28da0a06b3354680875722e62fbc6254acf9e023a2467f812d1ee93c6667b8b11238210446ee8de30bf23d1c78c8d65176e2b3c6f28dcf077240d48dc928b1b6940d658891c10822418c7af90351c12386439383b91cae1ca478c8bb71aca3d1c6668cf71b360b545928b21212e1c9c4368f4719ee2c446cd8cd519fe34047b991730b62254c7448d3f1d5e0be460b8c2b1896316c6e0917d220a3c2c6a95097a12e3c0478e8b5d185634fc7578faf19f630345ba8f67101a0c2c8b98d971a3a40da7b3c86d1622366c6718c5b16fe37047b38fa71e1645f2567d14323ce45748a2904122e60f5c6808c01159e356460c91051b82369475c8b0b17963abc6d0904e9d7337946e78dc5216d2b3e6f28dcf20623d7458891c1082237746f185f923722d2c8878b9118762b3c8524d1d92ae34747214f0b9e163ae46ac4c5b962247042088ddd1bc617e46cd8a0f18b63aea81ace190e4e1ca47a38ccd19ee340c66490349e333d1c6668cf720c63d7c58891c108223c6461a8ea321f63d1c67b90fd1622366c16a8b25164213bc2cd8ef2a1fb459c87e8f47165e2cac7f78cff1a02351c8b98d4b0b620be474487271c323ba287ed097228617446ac4f199c12340c6648f190e52386439390359e023c745ae8faf19f6303c671830b1b613c666818f4719ee45148b98c011dba022478c90350e4e199c5ae8fe09d4730d451a8f4719ee418c7af8de51b9e40c47ae8b11238210446cd8d572372443c8178db5193e37041dc81d122862f6c7518d0319fe34047048f7522e63c2c2d890fd22cd3a8e58891c1082237746cd8f0116ba3abc7ba8ebb04f210d47514c359a123d1c67b8c3520c634247a38cf71ebe2c448e084111eae38246648bb7208638644368f08986b459c61a9097176e3b62751d1b1185530d667b8fef165e2cac61a8cff1a023c246a3917306ea352c80b90b18b6243f617c8e88a12f1ca470c87271e022d7413c8fae9e8f258452491729eaf2c446cd82d5164a2c8400884ef1ead418e7108de120c636e461c8c891622366c65a927319563d1c93c5063a0c63abc7108de11872322484b8a871b3e43f461d8d8f1b822c446cd90b11cbe449458392731d461db45e28ecd001a299470c8db318de440490a910b241d3a8e3538ea2a0c738846c78dc1205e378461c8fb120c638846c78dc1195e40bc7d88de118722a1c6cf90fd1876421c6c78dc1156246b48be508793da483a831c82f1ab1428658392729d5f3fbc5978b2b0cf2183c8d04caf9c42363c6e0902f1f622a1c6cf8de121fa30ec61c8c891622366c72f9125160e49cc657920f216638846f08d8f1b823abc61c50b19c42363c6e08a871b3e378487e8c3b156245f45b38e211bc230e46ac90b1177e0ca490750b19c4237846c78dc1156245f46638a871b3e43f461d8ecd001a299470c8c6f1a122eb48584b678eda331c5bc8bc51d9a00345328e8f18de2d9c79a50979622366c64e8cf124e632d46dc4f479c4239145438d9f21fa30ec23786a7241e3fd46ac52ab8a9211848b95205a262283c73c4a8598021c8453681ed1bb639ec7f089371699419e76d8a651b6631bc68492149f8344c45078af9195626ac7c18b3f20b534ce675812d1e0536d65c88b8f1b6939065c88b8f19892dd65ba8b711f5541362998bb9209934ae5aa8b571ecd49863f08b7d24c1319e6ee84111a5a0db4434827d1b7a3fbc6338e032072388c7238b4f103643cc6958b1b1c8143ce454881b21e534ae7f78c671c06388c5de8b31166e2c4473391891c02352c7238cc31a5634cc81c83bb05aa) (q (ReplayFast.packedGroup 6 0x449c4d5843b1ce937be39d8d589c8724146f8517388fa45ca757d26f18ed41f66418d151bca373c8548a35162247042088ddd1bc617e46cd86bd164e2c8c63d907d224e39546d2926f22ba393c6d78c3722e53d1e65a8fef25562e5c6568b111b363224544927299070a8c1c891729ac3479c6b08e191a55358e5838c8124e52b4e569905a9e3333dc0ab8f00a5574aac5448f18952311f47a5505fa05e417c8be52ab9e32324c5558c3925562c448e084111bba378c2fc8a771b822a446d24edd962247042088ddd1bc617e45a58de51b9e45647d38b8b23712a465888d9b0d7a2c9c5918a8f152130e66f28dcf20623d7458891c1082237746e352aba55630e476e8d631bca373c78c8c831ad62aec55590311eba2c448e084111bfe3d7c7048c8524a629dc6ee8de30bf23d1c87c8c931b36283c69f8eaf21ce2bf456991c2987330e47218ceb1e023a246808dee9b8f494c8d290fa95a72b4c82b4f479c8633ac7a38dc70e523c745674dc79e8e457278ec7770fe63eba5aece9f18753b7661c8e4319d63c646438d031dba3c045ae8f1d05ba23d47b9830b1b8e303c78b4d639e322a2451a5237962247042088ddd1d762e6c6e08d5922fa41ec91b886c987330e47218ceb1e32321c0038dd91ac634247874d63800e3c6458891c10822358c61c86c51bfe3d7c7048c8522a601346cb8c831bca373c6b58d0f202e24547218d9b0caa2c8c5928a931bd634c4250808f22ce38d43a988651e25358e78c8c871c86001c6ec8c3919d615d46818d63009a3c426b1cd631f4636c46e3850f1e3530e66f28dcf187242a478c8c7b224e2aac8188f5d157605449294edd9a06390c6758f1d1dba37be406917298732a2478c507d96224704208907c9c873c6458891c10822390c641907d16220cc461580611c8634b478c8aab1bca373c8188f5d238210446cd865516462c9461c8d971c1232146f7912698733c647af8e211bc22a2461c507da0fa31f463f8a351c123d7c6ff507d9bca373c58891c1082242a493c8c8520f9320e5558de51b9e40c47ae8b112382104455a8c811906494c7048a771ebe3efc6e0507da0fa3882721cf191c862a2451a4e4382ae3c645558de51b9e484c63e8c7b1c8635aa78ccf19194628d4644928b158e412462d83771622425c8228e191a8e30ac1dc8e570e52328c9458f19146a3224563904918b60fd478581a31e8e43248318f5f238210446cd82d5164a2c847928c3112361074608830b101a334c7d78d9722e6303c6068db1206e34747045097a08a0ee472b872919464a2c78c8a3519122b1c8248c5b07ea3c2c0d18f472192418c7af8b11238210446cd82d5164a2c8484b928b1e32328c51a8c89158e41241bb8c5aa12f2b3c6968f2504a6203409691731f5e2ffc8499097206d41166518f0b1e3228d4644928b158e412462d81a31e8e4324684904498b72c448e084111bba378c2fc8de51b9e366c62d8b11238210446ee8de31b36429c75d8e711b8236dc8928ca52141316e93c8fb121ae39c48178b071b8249cc6508da4a0933c2c8648ca31d5e2efc8248e19001a3b32785cca3146a3c2c6f2846f1be1425e6978085212d3c2e78c8ca3146a40bc06c8fb0a1934a2c5638ca3146a32245888d9b193a33c467a927315ae2c1c892528b994628d478c928b219233d478550c9a51643246518a3519122c448e084111bba316c88490a717362eb4948510998b64a2c8648ca31e323ec4817910915ad2eb651a8b63178220bc6ac4c5b98b634fc9458bad158a328c78c90631ebe2c448e084110e5238646a38c2b1eae45847045291a5163c646518f0b14693d5e51a8b11238210446ee8f571aca4a4475d8dc1146a40bc7d8811721dd4a466f28dcf1622366c50792911f42435a6a3c2f904f23dca62dcc5b251643248318f5f162247042088fef165e2cac6818cff1a0238246a391731a96462c2d88ca3146a38643938e891a5a43ba62dcf19194628d49458c5b1e1633348648bad19f2462c3948e1919c60e8c3938ccb1e023c0c6bb87f71e793c2e6448b11238210446ee8ad7205e3ec48538ebb13da314a8c5d28b21922eb45628ca3146a3c648c54c5ba516432462d8e19175a2b146518a351e32462e6f2846f01b21a9c8c54c5b99460a9c62d8cd519fe34047b99173025a01ec36d8c4a98b71c9c94590c9175a418c7af8b11238210446cd82d5164a2c847808f031a6634b44068f7322e62ffc83f8d2f012a425e7798e08a193328c51a8c891e322c448e084111bba3d1c56b902f1f62429c4b690c8a517328c757928b209238640069246a5174a2c81a8ca2a5173c646f28df1205e3ec465180d9146940d62378a34975b328c51a8c891e322c448e084111bba37946e79103220a34ac8538dc11c323aec82489ed1be141266788f47177e2d8a651cf19242603646514da3a05e355c8f28da2a42737946e790311f66479460c91029d7f2ee475f50a79622366c65a8cab24e5439e58891c1082237746f18e711736479487350ef9622366c16a8b25164243ba6bbcd2d20c63d7c58891c10822366c16a8b2516421d048778e08994737946e78a9720623d746518d6b1576494c78c81512151328e78c8de51b9e42a454b90311eba2c448e084111bba378c2fc8d9b141e1af412a8b2716462c1c55a925314ee37046518de51b9e) (ReplayFast.packedGroup 6 0x32c47788d2d1e1a39ec8944d6d990637c26a9cc2b1aa62c9c1934d5394ee477c7a3928f178e37945808df119061ae48b94b279bca373c54b92131872477c7a3928f178e38f464f8ecd1b762c9c8815213a4263e948ef8f47251e2f1c6f28b111b76003438c8e191aa635b48ef8f47251e2f1c6dd800d1b563e9458891c1082237746f185f91bca1f048b98c8308de43e26b6cc2b160237c46419142a42703649094b019fde4aac5cb8cb11622366c1dd8b2316421e4c33b8ef09ce73fbc9558b97162247042088ddd1bc617e46f28dcf1b3605ac7398b011a1235b48ee916723423d1c7368bc516aa2d5c51a91f91b76003438c8a651d1e3ea463792930a2a32dc4728d8896032a5c87c8cb11602031462e846f187147e68fc8d6d1ce63fbc9558b971bca32cc4f68d631f1947e66b68e731fde4aac5cb8de51b9e40c47d88c511b3f367c8174d6d9a1235b48fc8e6d16f23d1c5e28fef25562e5c8f392131966390a6b6ce6d16f247748b391a11e8e2f1453681ed1ada3b3466d908f05d641347d751e7900e3cd28fcd1dd22ce46847a38e6d178a33bc6dd800d16ce451a8d0cf471fde2cbc595843d234139b67398a891bca35647d28d57146a40bc2378df09ce73fbc9558b971ce647748b38e6d001a3a3c8fc8f47177e479c7d288591c6139ce7398cb31c8539b67a38bbf19da3fbc5978b2b248e39b48d0c527234147e61dc8e19001a3d1c5df8ced248e39b42938fe09f4b3e945448de51b9e2e2c5c8927a9f4b2c448e084111bba378c2fc8a891ab22d2c6f28dcf20623d747d24e73951237946e790311f6635649098f47235a42cc88151dda5563fbc8ee8b971622366c1dd8b231ce6276c74a4e739fde4aac33b8b969b3f358c6588df0951337946e78a89152e1a9c2e88c38950f2a1c6cf8e451ce5358e6448b111ac6366a593ca771b823fbc9558b9719663d1c58891c1082237746f185f91bca366c35e8b27164633946768da51be222448fc4a898d4e28d27a3cb11238210446ee8f471d762e6c6e08acb15122c448e084111bba3fbc7a38ebb25562e5c70d8cb118a6378c7388ca71b6e2e6c6e090e71562397c60c8cb3224649e2873cfef162247042088ddd1bc63d1c73892ab172e386c6538db7196649e475d8cb118a632746e0902f177a439c626892b0d8a068c90c8cc71c3221b46214e1b962247042088ddd1e8e2e6c75d8dc11596378c7388e1b1622366c76e8d35238210446ee8f471d7637045cd8acb191249cc5838fef25562e5c5918b111b360eec5908ef11a5a3d1c87391c1082237745cd8ebb1b822b2c23786a7246d386e06c92789dbb2c448e084111bba3d1c75d8dc1205e2e6c5658c891b3649cc5838c4d21ce378c7388bbd1dba49e470d8f471b722c448e084111bba378c7388edd24f23fbc75d8dc117362b2c6448d9b24e62c1c8928f5f25562e5c1dd865516462c945908d2d1de243bc7048235031e30ac6cb84a100563d6270dcd0908de1a9c6298d5919e63b6470d907a9dbb2c448e084111bba3d1c75d8dc1173603645654e439fde4aac5cb8b111b360eec5918b210876276c778523798a633cc91b4f479e8e355c8178fef25562e5c6568cb5177a2cbc5958de51b9e40c45888d9b1c86459c76e8ae515fa49cc6f88c8318f621147d98cf324fa45cc73d8c549dbb3d1c6ab902f1fde4aac5cb8cad1dba320c9378ad715562a2461c4edd9e8e3fbc9558b97195a32d46f28dcf20622c446cd82551dba3d1c6ab902f162247042088ddd1fde46949558b97195a2ef46f28dcf20623d746cd83bb02d62c8c5908d39177a3d1c72191671aae40bc7f792ab172e32b46f28b111b360eec5918b210f2614b46f88eef19e634fc93e884522e534e67838d391a7e390c8b38cf324fa21148b94d399be22b5c62e8aab1a713b767d98edd18f649cc6448a35152e30e45c9843b1ce93b767a38d57205e37946f88ad7155631f44828c38972737946e78b9298f7355c8178dc1162247042088ddd1bc617e46f28dcf1b361af45938b2318fa31ec51a90af1dba39543949192a4fb0c9c2e68daf16c63b72721cfef25562e5c6568b111b360eec5918b21097619dc7774f47a5562ef458891c1082237746f185f91bca3d1c51a91e51c8649f457e8b0321f22c2c6668c8310b2450c5fe86b916f638646d78d79065e0c9c00a8c771d0638c46c18c131b9221fc851527d9e8e28d48f2927d165e2cac7f78de51b9e3c1491c91671daa3fbc9558b97195a29fc7a38c39159649bc7218a3523ca49f46f28dcf1b8a2c2c3e08bbd1fde4aac5cb8b111bca366c0b59173064e36bc8a18df10f263172782cfef25562e5c6568b111b36283c82d8fef25562e5c7218f47159629fc61c8cad177a2c446f28d9b02d63c147f792ab172e12ec8b38d3f146a29fc61c8cad19e62a3c68a4f059be21e4c62e526f9bca2c446cd816b1a6a320c62e8df0a2e731dc7a68bf922e534566418d15162247042088ddd1bc617e46cd86bd164e2c8c5fe884518ee0c9c9378daf1e0a344c8204e439e8e2b2c53f8c39177a37946e790a91c8637946e790a9159629fc61c8def1b82320c68a8fef1bca373c8548a3525562e5c6568cb51622366c12a86b920fa49cc5728acf17fa3fbc9558b97195a2c448e084111bba378c2fc8d9b141e1af45938b2315a6395469f8eae959f))))) (q (q (q (ReplayFast.packedGroup 6 0x46ae7108a871b7239148d58cab195249e47fa920ea35738947228db91bfe359477a8e21150e46ac67c917d1b1e37028d5ce251aca3bd44038bbb2356483c57e92071b1e3704892917d2072081c93c8db71ae60dfc7484d61977632ac6549279241e448c6b05207a0d2481a81cd0691cf246ac4f6920e9b7340e46dc4fd58eda3f5281cce451bfe2a1c71090392166483c76d800d1d1e34248a55039950237fc7108e45150e46b4237920e9db73b6c4f692789c8b37fc72286a71ab142e647190b8a03f41a482a9059195a304c811838b0b3a430a6ffca351bfd304e6138c8c9c4f2adc55e90aea38f41a428e91c6a37b46f48e04e4797fa391a709cc851c252e8e4d88ba30ce92ece7008dc39a9e352a74ec47d17fa3a747a54fa797162e247d34b0fa4aa2c3a74ec7770fe63dca625c80d1895342e67f82791e014aa606c8fb29f9333d48a2872922b236bc19383b91b9a3f244a98bb712e6003419e847d1e963d345d587c10ea64aa46858e9d0c1a16c4406904a9d3b2ef44b08e9c9bc30eec7124fbb93263892648c2d51c4949562498e24973f03dc7125069941e389278ac16b1c493c363ad8e24988f33dc1988c471e1a32dc78a89cb0dea2e7c83452aba05e368c6ab8b611ab138967128c8d0a7e2ff49558327177a49548118c911f7639bc6f08dc317663a0c6098e269bc3378435c853f19223eec737901f1a7e38946469255204640e42088ddd1bc617e47178dcf20623d748008e711f36472433b856b203628d47c28bda9bc337846c78dc1159632447dd8e25191a495481190010ad63e6a648cc911c4a323492a8dc320454956422925525560c9c5fe8e25177a3d4423e8dfc9b87370c7128c8d20023e6c0e58e2b1b7d32465de92ab064e2ff47128f4b08fa37f2955d039082237746f185f91c5e4aac64890f9177a327c6e78ec3237235a471892ab1cee4a8481c84111bba378c2fc8e2f192243e457e8adf1b4636bc29f920b196a432c5de8c9f1b9e3b0c8dc90211ebe35a46ec8e25191a40048118e0b2472470c27f8ff7016a3b1c5bd86b921e238d42d78d091d522dcc7f48b7f170244c47768eeb1a5a1f747888cf7215938c66848e311d8d44c627f81612262400484c9112992336bc8658bbd192233cc68490429cef432c81c84111bba378c2fc8e2f2556327c6e78ec3237238f46d78e25203e33bc8718ec721f232448a28dfca1974aac8659039082237746f185f91c5e373c8188f5d1cee426406c815124a54aae6d79039082237746f185f91c5e373c8188a3525562e5c6478b971ad236bc6418b11207210446ee8de30bf238bc5444b11a05e355c51a86a71ab1323e7d88fb3205e37c464786a71ab12e5e2378a349b7738f46dd4c838d721db464152ab81b228d2641cb7b1792201c7544a89a2ea37c27cdc53f1f3639ba83ccb31238135468598c189d7b2c0c75e50e399de438a763cec71ab12f6e51a8d5917b62d2c93d90a5171635427c2ccad1606471c5698f8496e32dc45b98f34a09b369475d8435216d477e77e8acd1ded336e1c2862b1fb1417e8988a0f1c02309c5af8d4aa06b378c2fc4de59792355c8f28d0d1a6d353e6028d4e9ba72ff435c8c76965b2cb46e94b319662374a8dbcfef236d48ce7f79232a4ef49dc6e951d59fde4752860cfef218138b67168dd2a417482c6e95255a4aa374a932cfef24c9382e7058dd2a3133fbc8c44d4f9fde353a7c9cfef1f2540767f7901c96273fbc5894b359fde2cd27cbcfef1f2d38067f78e009c4f389c6e9509f9fde427a7cacfef1f29430e8618dd29cdf39bc6e94c279fde309a7a3ccff1806129483f51c7995a2c0c82d51198cc6446442f8efc9973190465c91c69c8f2df47d550c59ba643147238e231c0548c67f792309ba7374c7f7cfef1e8e00348a38a3508de37927a3cde51fde3d1c81a91469e8f3d1c82f8cdb1fde477c9478b7d209a41e42178f72a0bf477c7a3928f178e3b326f2d1df1e8e4a3c5e38de520be37c46768a8919063d1c6768fef178e38645b1914695130034766505f9fde2b1482f8a35205e2a2406c8fb095133fbc7a38a89205e355c6ac8ac520be477c9478cef16cd3fbe8ef8f47251e2f1c5448fef25562e5c58891c1082237746f185f91bca3e946ad8c831b3e35647398c9d196232cc6538c531be22e9c6d2902f1d9a3ec4532876d22d939ce6ad8d351f4a28d453d8a7916ae2d548ef8f471ce64a3c5e38d1b1fde4aac5cb8b2f165637946e78b111b360eec5918b331642358c7838ef110c63cb413f8fc5158e10ec7b48ea5220545b66d9916c9b3f356c6418fa5146a3fbc9558b971bca373c6ab8d9f221d356e7d28a3523be3d1c9478bc715123fbc9558b971bca373c6ad8fa523be3d1c9478bc7162245cc7d28a3514f63d1c7f792ab172e37946e790312166419c6ca8fa523be3d1c947876d23f936566588d631b2945ce6958e191b5645cc3e08c2b245a2c048334d5b9ab2355c887902f1ac632746588df116c6356c92350679f4a28d47a38fef25562e5c58891c1082237746f185f91bca314c6f88ba7205e45f46b18cb3194e3ec48338da49f4b37946e78b11152e3e949098c391aa637946e78a97242630e453b8fa523be3d1c9478bc70f822c9c19391731ada3d1c5e391df251e0c9c8b98d350a023fbc9558b971622366c1dd8b231642) (ReplayFast.packedGroup 6 0x36451a4dff9b4628d406c902f1aae368c51a8fb116ce1a9c6ac52aba05e355c6ac8b7b25552cc62fc8e2f1b9d48264228bfd10ca3dd49048e89166215d4252929a9eeb118485f4d0b866245d43948e191b5e458c3938d0b1eea42c485f4d178eee1fcc83c5055977a34a467a8b631c3236bc1938e9d217d340e6818157254e42fa63bc46117fa31dc7a5860713ea4a6c7d74ef3990a32f47794d618d4e28d2596d28f031a02945968e66a3af0f2c8eb4e218d4e28d2543c92b1db234a615190be998b28d40378ed11989309634b8dd49e1b43146a7d05f004e353a820c2a3208135f68188fb3240a48ac4d590ae9bc344ec89e8c689f7732ec38e80d91036436c8458b1b24613af68348ebc9f0b41a47c251df9f76477a88ccfbb22312b567dd8ad495a741a45694b95a0d22e525a3cde1168d44f6834913c992332446be4c33986638925afd06916bd460e8348fa09deb3bd47125285a50a38928afd15f1c49472e8e58e24a3af475c71250f7a1ee3892956d2ad1c493c5678a9182a3c741a48f1529fa53e38927f8cfbb1fe1465e834919697a73c345e94d879b0e389289fd069227d4a268349288a34f41a48d34c2d985a38928d8d1b11c4947168e28e24a45741a491551cfa39e3892845d08b1c493e0e7c18e249c1338247af4d45a0d2351271ace351ebd3e667cc8e249f173e2c7124e87a0d23a1a755cf151d552d267dd8b4898bb3c5462e505da0d2417282dd06920b5416683490589e4737847915057a0d2415a92ad2550a413a566f08e949e0f37847834e3f992238fa77ecfbb1df93be67dd8ef89def3eec77b4ef399223bca6c8cc911b213bc66f08ef09ddb3eec7764b9f973e1852773cf0d1dcd3fbe7f78c2510dd3ade6488de31b7a3adc64283af24622cfc6944ad1a0d238946b28ad1159a416482d81351b0d450671391409973389469e905f1a9e009c65c4f77857e3dda816ce25204630ac9568c1298fb31f4640902c9ecb14544958f649b732fec62b4d5f900e357a908c47d1f7139e66488c95192638fa722ce71241d3d7e7af8e4516f639e48348e45242234646dc8a871c42358482a8d171a1239146ff8b7b1aca48446dc8a871c42201c68d8bbb1e6a1c840f68fcd1bb62a04563913320d22e740368b7b1776201c79a81ed1bb600546378a6d1a32358471d923f1dc6483c57e90571a7e36dc67d8c031fb63eac0d386071ea144ce8998d8f1b812a06540904b182e307c892927922ca43743038f50a0ab415457e8e4d241d36de7d78a6c9bff39146dc8a871c4237fc9078db71c4237fc90792111c8a2a1c1bb8ce715022de470b4db79b6e2dec59e4dffa42239146ff8a871c422ea48348f151c8a36e45438e211ac2484468c8af920ae34fc40391831a6a34247604ba99b6e0ddc540922313da49e2908d0691e2a39146dc8a871c4235844038bbb24222ea45d591ab248644f43778d3f167a483c8c18d091a6a3cd40f68ddb1e95490e71291ab1c8a36e46ff8a871c4235849088ae11752201c6448cb517763594552924314f2483c57e92851f162c7c4d6859513da49e48ca8bbb100e1db479a81ed1bb600546378721229a1454696923f1fba34c49038a851cf63ad460552079f76481c2d586df17663bdc8115195950246548b287e1240d2cf685b8e3b24f248148998d8f1b81481e57e9207185529e65d48e3b224a49e2921cdb91bfe39145438e211ac2484457091ab1752490c53c8afd241e38ec06c927894f341a47128d65154a322453d8a79196a3e2c6a2905b20aa2cf44d68207166a489c7bf51ab9c8a36e45438e211ac248445d48e799bfe39145438e211a1236dc4038bbb1e6a00546bc8e79150e46ac7224e79a4f239e44f6920e9cf3339c6c251aba44633a45405125919e26ac8928d8f1b8135866508d611b6d48469088db91c8a37fc7108a87235639e46cc9022a47f337491f4cdf99ae337a6cccbbb0f82366451f8625241e27b493c92930e422a147344d99a0d23c543e088071776366489e8d3f1e6e1c840f68dcd1bb6183423e8e6917f231dc8768d352306483a79bd2931e6e49e413689ed241d36665dd8d0d04ee2dec6e687211b324aaa73cce45150e201c5dd8e79150e44e451f8e22a27341a478a92111b7244f469f8e45150e388440391391a7e391454388071b722eec5cc9069150e391413688071b722d7c60981ff1d812e665d98b37004e304c8808729077237345cc860ca273483c8c18d351a1244e423e8e229cf339e451f8e229cf309dc6e687211a12360a89ccbbb0c1a3734390822922723cd25d9cbb3191948467228a87100e38845dd8db706fe48446ff8e21150e36e49218e7920d2389478a8af91b6e322453d8cb50246030409a88e31d6242e46c78c81154637047c58f9720b644cc891920f1d562c5c7ca8b411f1e42747c94f95962e2c4c7ca521184ee2dec6e687211a123cd273cd0691b7238846db8a871c8a363c6e08e7920d238846c78dc11b722be482a8db71c8a2a1c558921119d244ca73cd12522fa39e493c92238eda35cc663922300293e5e712813515f2322465a90b915463e2c6408123167a3e5c84f8f8f163240728d5d0691c4a37fc7108a87191236e465a8e45248646ac57c91e31b6e35849038123026a42e46408aa31dea09c45828f8b1f06416c5a291d51f2e40ec84f8b191f1d)) (q (ReplayFast.packedGroup 6 0x1044701902f1aae38845fe8bbd1ab21db45bd8ee30d72360c3908a6d002a07b46378ddb19be3eac3778cdb1d062fb47114f3b963a32fc3548f989ac335846d18a35205e3cec06c8fb09e7740bc6ab8da31fea35646d186a7146935866b08f3b1ade3ff46298da308de28d2629cc531d76368c51a902f241e368c51a8a8b18a634b45c3917d1902378c2fc8ce91dea379c208902d1c121eac71f8cc3185533a66d18a35151634b45c3917d190235946748da5227a478c85b8de720462b342088c8d224238240ab8d4ea41f03647d8502d82ae40b26a7cd4f1825448671f8cc318553ff68178d571ffa35626b7cda3146a40bc6ab8d6f1b4628d46b0902f01b244847d84d6f8d4e356279dcd611e76368c28a8d6f089235945c3917d1bc617e48178d57241e39c46398c53209a35846d18a351e7640bc6ab8ce90d4e3562826cda5209a44f46ac8d3f16f60d0c5dd876d22424aac198836d046a1c84536801503da3a3c7e88f9f1aea31bc66f907117ba28fc67e8fd90186348461f8d7b006e3f7462b50719fae3eb48388c01169a333c62b8bb50a82138c7bc4fdd80da3f72639cda308de28d2907cda3146a11bc9074f3b9b4628d481780d91f6135be6b08b8722fa35bc6d18a35190240bc6ab8f3b1ade40bc6ab8da3146a03643538fb11a12356419884c516f631ca79dcffd1ab213145bd80d91f62342428a8f3b002a31bc65b8d2d046a3f343d58e09169e10427e6c56b1f9a38247098e3f1986455a7e6c411218a4ab48e04ffd9b461a9c51a4d6fa05e355c6d18a35068643763538d589ac3368c51a902f1aae35843538d589ac344146b08d1119f2368c8178d0d16f21db486e8bbb100e35cc69b872114da00540f68fd11ade3e7c6ba8c6f1ffa376c7e68e0f21b93f3621787e1134e2ed47e68fe1247e2ff435c8f51182a2f9c4808d211e7e27645b68b58a47f3f348828cf916f22eec6d18d730e4229b40f68d111a1a40bc69b842f176a269c3f08ddb002a3ff4637876d198e33846ed8fad180248fc6008a191dfe3c2466e90370cde3a0a91fd23f206e19bc7414be797ce33f27e6d10519f22de45dd8da31ae61c8453681ed1a2234348178d37085e2ed400a8c6f1f9a37346b49223100e1db46638d5719ee310c83d8b6d16d6412c5d28ce3069234041298f712199412e8828cf9205e355c306904b1836333c866846120092ed63778fe103863eb4667cccf18022ed28fecf75236e47f286ecda31ac22eec40391051a2234348178d370fc2269c86e8d650c0e35cc3908dcd1bea00547fe81ed1bb63f4c5c28a6d085e3ebc7a182bf1ea21fcc60b8c11182a3bfc5d189df16de3c9a7a1cd61220a368c6b98a6d1a222eec686902f1a6e10bc3908dcd100e3ebc0f68ddb002a31bc6b78d650c0e0d8486e84ad0eda2de465b8b6d16d60afc5d18f511e86305c7d78c03181e44726b0d02f1b4628d406c8fb09c8b32c46568e449e9f2d746948b2d217e3d3c7744d2796ba33b46948b2d217e45147a7cf4f0e5236bc1938d2696bb47045ae8dd51ac242ac7338e011c062a046f88e2f0bf2378c6ee8bc7193a33c46728cef218a31a4854881b197610ec7918ef1168e1e8c5d98d4b1bd22c6c5228c6721e63892633cde71b7a319c110858f1ae12f1e5408b5d1be238bc2fc8bfd1ac2378c6ea8bc71a5a4a9c862843b0cee12d48548de71b7a211489b4bc796ba2ff46ea8d612156399c71b847d165a2f1c71e8a8116ba37c45fe8dd51ac242ac7338e3708fa38047018b2d178e206c65d8e63146a329c6598c6921521ba475f828b2066003438c8a65201a451c6d98ec519b23ea2731cf23168e2ecc6a58a451cc621146f34e3da18a3dd47a583271c7a3b326b0ca8116ba37c471785f91bc637746ea9031165a2f1c6b08c9d1f76470438e90bf08fa2ff47dc8bfd217e11f464e8b2d178e3dd47308f4b20f2173494c8d2f0cce39e46de4fb9a18a329c659881b18d21ba475f828b001a29947dc8dab1b66349435c837b0d4e3d2c5cf8d59185e2fac1308fb31e4a01346f44fbb9a5a32745fe8fbb17fa42fc64e8b2d194e19dc6348de7051621149084fbba54e43128ebc68123ad35865ae8dd5178e358466e8cf119de43147dd86771bce470458a92609f772d746b08cf1218a33bc6ea91c11f7632ec40d80d9217e2cdc23e8dbaa4c33ad47dd4d61a38242fc38e8a8116ba37c471785f91bc62cb45e3847d17fa35845408b5d1be238bc2fc8bfd238242fc23e871d1bc637545968bc71976206c06c908b163636ec6968677096a379c6de88450b1e49847dc8e330332440a6b0d0c51eea39847a590790b9a240c67f92991bbe34bc3338f011b7a34b46618c851c7d4a9e7ba90bf165a2f1c23e8e611e9641e44818cff1bbe4a9a6ddcbfd16ba37545968bc7168e2ecc70191411c4e436c6dd83271ea21ae46b08d5896bb11bc8e08b5d165a1a5c2759153198a0c9c0068dff1e2a31a46728ebe9bff42fc5e38d65169e3dd474e4b5d9b9e11bc5ae896d21512d766e7846f146a2a5c8188f5d165a28d4275863f198a361400690e29b0b36145c88b8f16b9361693d8b8b17122d726a0cd41215631746ea4d5196ae2d546768d51235a36147088f689b4334046d04a81a1aa399c8178a811f6233bc947902f1aae368c51a8dff220a2a047d88d090d4e47dc6ac4a819b46) (ReplayFast.packedGroup 6 0x34ce3748d3319d61b6c66a8c4a9917368c8e08d3d218a345c7ba90bf08fa2ef46458d651b9e355c81890ab146a3d7454b8edf196a2be457a8da31b5e454c77484eb1be12bd619380071e962bd45fd915f20f248c492985b1197e13ac7448df11dd23e644a98c0320f22ec48a08e67246243040138de7218a453c70c87271f9242c27ccce191f323f246f3906901ba3e848934edf946a34f48628d171eea3d3c85f847d177a3b7c5fe8f4b064e36bc8a98c9f1d863ba42758ba69a7b2ff48e0881b1a7a42fc6b28e8305462d7457b913b15f232b47228dd508de3aac6a08b2c9c8b35948e090bf1d060a8c5ae8af722762d7c7228de317de2fac40d8cbb08fa2ef478680d90e3a422c58d8bb31c062c34584914121b63bcc6de8cc9172a34fc25d8de7108a08d42c78f511b56498a5cad13b195a2be47918b951bc244fc6968d190d8a39647924f0d9aca2d7c6568af9197634f48558e671c063c345d98ad316363e64568912695ef368c40d8dcf1be240c42378af7196231747ae8a351da243ec54b8f5b156a2aec8574e839b46470440d90bf1aca3a0c6118da31d062d748e0881b1a7a42fc23e8bbd1aca34fc7a583271ad23a546f8913b15f232b425d8f0d1bce399c6a08dd52282389c5b086a71ab1308e6118b5d2382206c65d90bf08fa322c6b2913b1bc232d457c8cad16be44f482d86e918662b4c7838f231a76419457e8c5d172a2b4c7558b510182024c830905103361dcc2265065887619dc0108dd51bce419442283e71f86393c84a8f91064e240c6438ac91bb240146b590d716ca4602611cdcf1be240c42378af71962317474a8f5d146a18fc7688c23064e33848524e95903611bc57b8cb118ba454a722cdc11b462d748e0881b1a7a35946c785f91ce239147178af91b9e37c42378eab21562cb60608e671e1a2e52741cbbd217e254c7418d791a12369a741cdc1238242fc4a9881b197611f45de89031e963a0c69f8b2d1a4a0ecc6f386771e463a5464e8cad196634ec8208ebb22760ee470c8dcf1f9e3f7c436837b1a3e2e7c38e88a91a1228d48548dbd20d633240c78f089de712d47794b6197762dec1a18b609aaf368c85f846f1be225847748daf064e38645db8e9c990b36f42cd8c849b8f42fc6e3846f08c2368c6f185f91c5e355c6f84dc79bc617e471784611b9e40c47ae8a35152e371c27590f91aaf3ba45db8e191b5e0c9c74e4c85990a07a4661ccc31c7d43fe8218bef208d3da65aa8b571ed12c1e7ae8b07082237747c15035a06a40c2583cf5d20622c1c6e7913b156e2b1487f8d571cce2ee4932921722b228d46778ecd001a38645ae8d2916c533be6778ced1f6a27b46ea52178e32485a583cb071b6a37742088ab71cce3d748188d57158a43fc5c78b9101b211bc7da8d091baa2f0c68d8e7b23122f0c68d8a871b1a31e273dced91c223d8a583ca35158a43fc6ab8c9f064e36d46ee8411156e2c1c73d91bc960f2c1c6da8ddd08222adc7338d571cfe2b1487f8af31b6a37742088ab71cce355c73f8ac521fe39045718db51bba104455b8e671c0230146a58f5d2062373c6ab8ac521fe03642378fb51baa33cc8918d0b18d243142d581ab17292bce51a8e40960f355c2528db51bba10446018ab71cce39fc8c48b070b9a4a645a74b079aae36d46ee8411156e399c8c48f5d206239fc5538ac521fe2c1c7208a351a3631e457992852381351665589ab1a89346e694846f1ba939068c48e411e8e2d3a6dacf831eb939fe7ae8e7f1b6a26ac7da8d651aae2b1487f8f5d156e399c8188dcf1a362ce48de905f1806129467f8279253206542a8874f0aea34246234d1b9c02346c6a584e300da4a247868f8724994a266f088532512327c2248f28a5130c9c73d4e7f882237748188dcf1c5e378c2fc4f839bc617e47178dcf206136d66b28d57158a43fc7ae8ab7216e36d469f8f831bba10447338f0d206238046e78c6906ee39fc6b28e671e1a34fc59c9289237a375482a8e411e8d39fe6a584e3025a39ec15f8e7f04513e0e7ae90311b9e38bc6f185f89b6b359485b8af9158a43fc7ae922b20b63ed465490311b9e37546348bb70532448c6da83b91a1231026abcac521fe3d7455b8d5720623e0c2088e671c06379c13890c1192a2adc73390c104e2380c6e791b11dea32646498a35185a417482d8db517662bf41dc85ab1baa31a4694915c992b359457c8c949f073d748188dcf1c5e17e46ee8de2992b416c82c8c951926048c5d980dd1f062bbc7cc4d579eba355c89d8e2f0bf2378c6ee8d270821355e6e79030a06b40d46e7502f9eea3c0439385751b5631dc85f4dc19b82368a81ad0351c5d368e6d18a35205e355c77186a71ab13b8e6d18a35205e3b8c06c8fb09dc7368c4038ee3178a34348178d1119de44145b38b791ae634dc7ea8a6d181e305c7d751059b461db477191f722093b8e6d18a35205e3b8c06c8fb09dc73b8c6b08ddd082240bc6ab8e211ab247046ee8411169e43547338e3717fa368c51a856b1a2240bc8db91d71eea2f2467b8d030e4e36ac54851d79b7a321466191d7192238fc8be8d2f1bc938866d186a714693b8e6b08ddd1dc6344486a8ddd0822380c733902f1aae368c51a8e21177a356469b876d23fa34bc4d38c131b7a12d465e8c85075e38fa771d1051b46112428a8d6521aa))) (q (q (ReplayFast.packedGroup 6 0x38442248f650a2a36bc19383b91b9a24ac5db8c271bfa2f945f98baaa063378c2fc8e2f1b9e40c451a90dd81b23ecc86e4c7d95f2378c2fc8e2f1b9e40c463e8fb3221e35145518fc121852eae7a58bab1c9636e2954cddd25521a9c6ac5233a46640ac23784eb1ca1381606c8e0495732ae45764ddd9bba40d27c1cddd1f054a1e6ee9286973737745cd4ebb9bba3aec6e04bbd977a467c7af507fa0fe382274fcab91d3d378e6ee8de29be337c46d14e35a0fe38d2728ce511572494a6d2cda51b813e067288ab91f0137e655c8e51105e37e28a2cddd1b46378c2fc8e2f1be137e639d9252a46748cc6d18ddd1bf2378c2fc91451bba2ae47288bb92056378c2fc8cf122b22e9c6d0924712c242cc60090e31f6203647744c019bba2ae4728902b1bc617e46e88d590ba21a9c9295247957239445dc8cf120562f2c9238c0121c63ec406c815124a5491e6ee8ab91ca240ac6f185f919e245646e88d590d4e17449295145984e38bc6f88d432289408e6469022a28b33b46138dfd228a386400692469dd3054492950b3962a404a6d0d02b1b4242cc4b08a491c4636fa859cab91ca22ee46788bcb1802438c7d880d902a2494a809d01300193ec66ee8de30bf242cc7d84c01801a300470c8ee9202536866ee8ab91ca22ee4678902b1bc617e48ac8dd11ab21a9c2e89252980330046d050b39c5e373a6fccdf92165449e8878d589bf311bc51a50b39b4637746f185f9216635447178df0a16748cc6ee8de30bf242cc6fc862519da2ee40cc904f001a386468490469bf334ac70c91751bf238bc6e74a7b801a491a859cddd1b46378c2fc8e2f1be135466ee8de30bf235448598dd0a20734ac5d38e1922e937e66ee8de30bf237446fc91029573377455c4e519ca237766ee907f977a1042915d2051eee48aa766c4ab1d992e0e8918f699c223da2766c4351ad545668ac87191d992dd67d38b7517063ea27bbc9ab1ad52fe65fc83911c3236bc6bc83271e9643b47bb8d050c0e41fa6c7cd8f1b812ae655c8de30bf12ae655c8e2f1b9d2ae655c8a7b1566449a815cb07205539468d28e50977b2ef468b84511bce34a493b8b0e9a5334a47ba90c49a5334a471785f91bc62ef468b8209185e34947a68bfd1b5617942e68dbd1a5238bc2fc8de3177a345c1048c2f08a2379c6838f7311fa456c3a08b4e9e9b3d3407490be9b7b2ef468b8d291c5e17e46f18dbd23820bfc87b4d179a52345c5ae913b1c5e17e46f18bbd156e380c7338f3b176642146c88ab7218a3cec9188cff210a380c5d98e671eea2c3c5de8bfd1a52345c5ae913b1c5e17e46f18ddd1e3215d433390929e333c64333929b210617347fd8e1d238242fc0e5902516ee30bc696893b0fba37a477e91df04c20bbc0c090d7184a2e7a6c8cdbd130e166c2778e791b222d2477b8ad5155e09c45a9810920ae40fc5748ae70ae6495454d8ac29e77399c5de8f3b1a5238bc2fc8de31cce2ef48e58dbd156e2cdc8de90c51eea2c3c5fe8741217e27d48588dad25453cee6f38f3b2381399e55b8bbd1cce34a468b8b5d227643048428b37163e2cfc59d91bd1cce34a468b8b5d227643046f390c51eea2c3c5fe8e031c5e17e48e08e2313ea4a8c19389031bbe42c46968e3ea10b379c55b8e03246247047118b15218a33fc7ba8b0f17fa211484284a51d6a3d1c7e88baf200e36ac8079025254634845f8882b22fe4822862cbbd218a4ab48e04b0f9cce2ef48db90c5255a470255bcbbd156e2a942b58b0f163a470255bcab7157a40a45608abf1a2e494c85584eb1ba9345e5de8b4f217e2f0c68b8a97177a2d3c5e18cf5217e36bc68490fe952f0c9c54b8c770e512a5e4b08ee89a5334a46e790ab1c06388c6d18d291b9e40c47ae8a35152e2ad49298c1d18322ac467a8d291b9e40c47ae8a35152e2ad49298bbd21562ff47338bc3236e40bc67f85d120f2361435c8c74983b13ac6f84c199a52373c8188f5d146a2a5c55a9253156230646e08c1d1a5a2ef461481cb1b9e34a48558e67146a2ac47a78451154e2ac46948dcf177a3814854806108a230748558e67146a371c54b90311eba1f9c6c2885923f9371e7f88dc6954f35ac55389ef253e09c45648cc2a53f370494f8eed1b7a430475d4c199bce0cc40a890a899873aec6618dbc9fe337746de8de909de3fc2702d0311eba28d454b8ab502a2494a60ecd291b9e40c47ae8a35152e2ad49298ab102ae05448544d299b462ac42378df117862ef485f8d171a521ca46d7832718ed34a66d18ab108de37c45e18d2901b23074684904295632ef486292ad23812bb65768d849f6340c47678fb31f622ac460c8e04956b2ad455d9126977b470485f8d65177a11f469e90c51e9e3dd468b8c8b1c5e17e46f18bfd1e960c9c2e689031b563f946ef91531d6e3d1c94c8de71a5e199c64251539a7a43147ba91c1217e345c23e8bbd19162ff47a583271b5e3ba44818ddf1b563d3c89d8d65146a454c64f8ec309d637548558e671c022c6c57c8c051e8e352c6f38123071648e482c4b1ba4622c6c65f90bf1b5e3ba47f28e2f0bf244ec83c92310b623a246968d3318d237848f18b3f1c7e379a75bce2f0bf244ec85f90790b6234cc7448c691bc234b48f18eb70e82379a71fc7410662378c75b8dbd146a22a471f8c9f1d86422c63f8c252205) (ReplayFast.packedGroup 6 0x38444368015206233cc42c8b70a06335fc6f185f91c5e373c81850419bc617e47178df09db335fc5a58bc11db2378c2fc8e2f1b9e381276ccfb119e6216476c904107223fba686d02b1bc617e47178dcf1a1a40ac06c81511ca140c67028fb09aff2d2c4038d5e9b87009c0d58dc29abf09b46af8d7f2062360a5a5d02b169648cc7d78d3f0976009c0d58dc320462f0c8768f8321b93ebe51a8faf1aca378c2fc91571c5e37746e78ef5176e43748c48c2a96972d2c6e85189a31243b277ad2331dea471c89350dd946a45d486e4d0d9f6234346a18ab89f5f3ebc63c8bc124662d7c6738d3f0976009c6e1902321da45746f185f91c5e36946e790b716f62f0490291ef1f6229b45428cf320823eb28aecd4322b9339e5e08de30bf244f46d28e2f19ce0a646e7922b1cde3ec27d7cfaf18f13a361368bc11bc617e489e8da519ce068c7469047098a3da27d7c26d24662d7c312880716f63ebc0138dc31abe37f27d7cde30bf244f46d28ce71d1931e68158c791f5e374263cd23315f232b463c8d4d24662d7c0138dc322ad35365698d4c98f328d49198b5f176e2e0c69f84bb004e370c81190ed22ea37743538d5901b23eca876c84517fa1ca46d7832721da31e47a88be91f592e0e51a8de30bf244f47178da51b9e2e0a7c2d2331bc617e47c28e2f1b9d35369198d4d1626455c65c8f809b1f363c8a28ebb14f649ec8d98d3f246632ec6f185f9251e206c33b8f23194e32cc6d28fb110b242d28d9d27b1ba240ac8d9528f944e4a3c811527b946a036451a8de30bf238bc6ee8dcf0d4e49ea53dcb1514f633b45f0800d1c32404a53dca7b1ba240ac8d94dc39b8638028d9c5d10d4e394253dcced177e29ec70c8d092365363e6c78e711d7634ac70c8f1e9ce3378c2fc8e2f1be1363e8a28de31b1e39c48a48de31b1e39c47118de31b1e39c41c88ccd19da45645dc8d092085388e5fe8e230e5236bc19391f11f59388e6df8ced177241047115149a51e455a5e5d28f22ad45665dc9159179645243944d2b9a5628d46ee8d511cb6437278fcddd1e3d3ebe2e886a71ca1452670c800d22923ebc5ff8d0516e940c67d68a6ca083254c820501399da2efc8098d0921fd3c7e6a88f1ea4f735446ac927b1cb63eca919d02b246611bc2758e50a46748cc8189101228a416c67a8de31b1e39c469f9143218e334c3945143984e350c8a18daf064e33846fe5143984e350c8a18c271bc617e47178dcf19563ddc82e8d4322ba369410385ab1ad6473c8614cf5a05644045a58dd0a287450c7d850c7815a431a82dcde3246644046c78e71228a40c469f85f91aca2be489e905b1bc6363c7388cf51afa34fc6b28af91bc617e47178dcf1d9a469c82c8d6b12b22a7c52b8ee69afb35f46e8505b9c5e373c6d28ce71afa374476691a720b641646b5813502462a7c8e290c3168a361a737ce8b10b238646bc8e1110da00545b84d7d9a7e359489e8bb71bc617e47178da51b9e0a649158fb11d16216470c8d791c2221b400a8b70a20340c48808d7d1cde2f0491992a91d76309c7c18a35100e3fd406c8c511dea408c8e880151af2350c9165101a06234fc9198de30bf23594880910716f63aec89e8da519ce385a883d107184e350c8838de30bf234fc6b292331d7644f46d28ce7176e28d45ab8b5516c61ca47d4912317c944066f185f91c5e37c2737d23325523aec6f185f91c5e373c6138f831cde28d45ab8b550c4a4404312923325523aec51a8b5716aa34fc6f185f9227a31f46d28cf3125645d43628729077238647d48e571fae21b42248377222e47b47928c1117ea41ba880d1010e520ee470c8fa91cae37347eb886d089243746848cf30a2a445c6508377174647b4792847d057e41ba650cda519422c0c6ac910f1dea38b48114ca1994234fc82b8d190b563dac60a8d4a9c5b26d449b8e2ca20328d48ba90dca5534aa479a9100a553377478f872919a71ddc3f98fae9e3f28d48ba90dc9afb378c2fc8e2f1be1441e51a8d3f1bc648cc2fc8ebb220e38bc8b18dcf0e5245d46be51079a7e35949198de31d7644f45db8b5716aa17e488387291f522edc8838e1910da0ee472b8cf50c4a28d46d2837707ea3c7c7928cd312364aa44958f0e970735f45c191749afb35943538d7d1ab140c68189145225e3d940ff8cf51782431c70c8d791c2221b400a8cd7205603640a88e5099af3ec442c8b709ecb309c6a1914517823d946d783271ba53d968a28bc1199a2dec6e98bfd064e3d9466b8fed1a123b027b2cbc11a12410a760cbc11b4e1e3476050c799ea2f0468490429eef233c7bb4b7196e2431c7b151efa40a47bc7d85205a40a3dda897d02b206237445a5c6a70ba239426e8d02b1bc617e46ac8dd1169644ba79ac26d17822dec5ab8b550e5235e47d48015098a3cd263ed2331d7631f43538d5897cb48cc75d8c7d0d4e3562818d0311bc617e45f28f652202452c7b44be5984e38bc6fe8d5f1be140c66f185f92062378c2fc8be5220614542248de30bf238bc6f88bb70c4a45d488b87291c3236bc74e91751b5e0c9c70c872707723f3c67b8bdd1a0229247808061244a41b274ed163064e3a747b74be5946a37743538d5901b23eca818ce2f206237c27b2cde30bf238bc6f8514ba20235e400a826d229540c63128b5516ae40c48ba87291f52)) (q (ReplayFast.packedGroup 5 0x48ca8a2cfb308de28d257ecfb315fa33b2654cfb3195233b27d9cfb3228a3ecc6f185f91be2201c6af4df19c5e37c28a2d145228e3ec46f185f91c5e373c7024ac5958a2cc28a3d2331f4e1ca48a3886d0c6633cc7458859053243827d9cfb3228a2e2c5628b8918763e0c9438f5d1bf23b3a5c4cb8b17122b1467692331bc617e45db8fa70e5230ec7c18e2f1eba373c8528d6b1d7a369414c8d0918812cc66f18b311ad54a1e5c492871d3e17e48bb8f5c9f673ecc6f185f91c5e37c48ba8b9b176e359470c923316fa1ca451a8cc717fa47c48db8d2f211d38669198ac519da3ecc6f891751c3221b45cd8bb70e521894554892b19e6373c6b2902308a22ef46d78b0317fa356485782ef23e234fc66991191dfa3bb456e86a920ba32b48614dafa4662b147d98df119e624ac8ba8e1910da2e6c3128bb71552408c5de8d6508a228d42b58daf0e52373c5528c8915f235648578cf9246632d467682ef199a32347238d4315c24a147c58dbf135a30dc77c907f1cf23a1a8f8cdaf064e47c45fc8f6e95f31a9c51a4b9b958a3ecc51a8de30bf238bc6e78df1173633e49198ced22ea36bc1938e1910da33345db872907721894554892b198e378c2fc8af917fa391c377913d19da34fc6e18f4b22c6309a89ed13d2302369257cccf9246633b44718af91bc617e481191e323060bbc7238da51a7e407c2a083850d8a48949344b9ba15e1a9c6ac4fb3946a378c2fc91771f66036451a4fb39f661a9c6ac4cb5996a33b69198ced17363aec8a38633001a21b468490de9d773aec7b1896d1f693d8e6768f631ca23ec44828eba9ec72b146768ebb1bc617e48bb89ed1d9d33b675d846f14693aee75d9145173648cc6768fa70e522edc7b18d0921fd3d8e5c48b8b24663d8c7618bbf1ede2c545e59233176e33b47d38729228e00348278d0908ae325a5cdd2331736479275dcebb199e48cc51a91ad1bc617e48bb8dcb01b23ecc3538d58999f378c2fc8e2f1be12efe9198cf916fa2efc6678f6e9a5f48cc6138d2f134e41fc25a83af1c252b16562923297132e249194cf999f248ca5c5cb8b246748cc8158d8f09d639426c7c46f246748cc6c790411b862d2c6e88d3f16f63432820cb7b1696374482092331b1e339c9568d6496f72d2c9198d8f16f634fc25d8dc3204637f46a18b8296f737445a590411b1e48cc5bd8e8d255a35926e8cb4b2466363c6e88d3f0976370c8118dfd1a86254c5e190ed1a12369a5c1c87b178643b46848da69ba3363c6e8904124664ab45c14dd19f0a37425c1cb4b1b1e2e0c6b24b4b9bc617e47178df0a083363c8208b4b178235fc76c8e191af2) (q (ReplayFast.packedGroup 2 0x33b469f92871f4e2f4c9128e34a32f45148cb92871a1231127d9c46f1f6545168a28ac4a50f4a1c5c54dd3a466374a676cced19522bf456951979952465c6764bd395fa2f4a912d2332449311661d8c449f4f12ac6764c5d9f662bf46548c5ca46748cc2e64c3ba46629b25c5d145171630ea919d1451f4e) (ReplayFast.packedGroup 0 0x465c5dd8fb3228a33b469f8f831eba394462e8d351ba5465e8cb8d65228a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6040000002100040080050000000000000440000002040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6040000002100040080050000000000000440000002040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b120 : plus l z d 120 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j15.mpr trivial)
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  exact peel_all [9,34,58,66,73,102,106,160,162,175,186,200,205,234,241,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b36,b51,b53,b80,b81,b87,b93,b100,b102,b117,b120,b121]) rfl
