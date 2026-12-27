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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4440541)) (leaf 139100905971885)) (.fork (.fork (leaf 67626206978075) (leaf 70926889590881)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 136903762043093)) (leaf 85214231765019)) (.fork (leaf 4456905) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 4374837)) (leaf 4555181)) (.fork (leaf 4440475) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 443777786579)) (leaf 4260129)) (.fork (leaf 4243835) (leaf 4473299))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 95118293082253)) (leaf 48934106603603)) (.fork (leaf 851768033450251791294590943256) (leaf 475322802985))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 46734412161093)) (leaf 599)) (.fork (leaf 132505178595533) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 67626072694811)) (leaf 58384685)) (.fork (leaf 66526426865689) (leaf 39192829977))) (.fork (.fork (.fork (leaf 4506083) (leaf 58384705)) (leaf 35736342700049)) (.fork (leaf 123709622493385) (leaf 66527500738633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 985452865374135659451705769998)) (leaf 138005018599603)) (.fork (.fork (leaf 1044890912811712427400822308902) (leaf 55531042086981)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 15971647750865510403)) (leaf 42336097181701)) (.fork (leaf 52212482138) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 76424849481731)) (leaf 4530727)) (.fork (leaf 95115071037453) (leaf 54483429))) (.fork (.fork (.fork (leaf 450892194535) (leaf 18144022454287)) (leaf 4571535)) (.fork (leaf 35738356211759) (leaf 141304358969585))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 451026428647)) (leaf 4522397)) (.fork (leaf 4276505) (leaf 4473289))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 53025075)) (leaf 69823350956087)) (.fork (leaf 101716972740661) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4440571)) (leaf 122608365592731)) (.fork (leaf 53823291506) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 51129505521691)) (leaf 54335955)) (.fork (leaf 72019286728707) (leaf 29139004497941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 70926620958809)) (leaf 136905372803303)) (.fork (.fork (leaf 56548065) (leaf 103916265447477)) (leaf 4309291))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 985462537371051437238592258062)) (leaf 861672762837928402911926845468)) (.fork (leaf 123709085556881) (leaf 69825364353055)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1163730740281207899548793618518)) (leaf 43432789811215)) (.fork (leaf 137997233119323) (leaf 128107668906121))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 4456841)) (leaf 139104127393965)) (.fork (leaf 48934106505241) (leaf 69825498701903))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 51132727140421)) (leaf 98416693764227)) (.fork (leaf 124802288099427) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 97318389293101)) (leaf 4210991)) (.fork (leaf 16079734143533146123) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 14844950634499)) (leaf 131407277777123)) (.fork (leaf 136905775308983) (leaf 4424081))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 437468783299)) (leaf 4260225)) (.fork (leaf 1104319288879598739917588643902) (leaf 1138976170883411369896697168012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 70927023743041)) (leaf 4587977)) (.fork (leaf 453979579121) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 577)) (leaf 841863303177095435342177665044)) (.fork (leaf 1228113899115946189564484649072) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 43431850270727)) (leaf 45631544647683)) (.fork (leaf 139103322218653) (leaf 55990941))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 4374849)) (leaf 4407803)) (.fork (leaf 635) (leaf 34638307647519))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 688339999733990172990103502854)) (leaf 4260193)) (.fork (leaf 55528894341157) (leaf 4506023))) (.fork (.fork (.fork (leaf 54352341) (leaf 812149115899509319876720754696)) (leaf 135805190037671)) (.fork (leaf 55073325) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 53221707)) (leaf 1188499817268446144018875940960)) (.fork (leaf 123709890896077) (leaf 4342033))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 1188490447982663666200514658400)) (leaf 55827081)) (.fork (leaf 434515632827) (leaf 72019286777859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 67627683438643)) (leaf 53331750395977)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 657)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 4506029) (leaf 461630923525)) (leaf 653)) (.fork (leaf 4325697) (leaf 4440469)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4440477)) (leaf 4587989)) (.fork (leaf 48051224604) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 53926305) (leaf 4555261)) (leaf 67626341195803)) (.fork (leaf 101716973494325) (leaf 48933972287557))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 39058595863)) (leaf 140204578857083)) (.fork (leaf 4473321) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 1247920940039705221737177874552)) (leaf 112707257376845)) (.fork (leaf 140204578824383) (leaf 1183547452611514839356069363806)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4243741)) (leaf 4358525)) (.fork (leaf 56187573) (leaf 47830433718279))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 70927023824991)) (leaf 39033669476355)) (.fork (leaf 132507057627309) (leaf 42951385169))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4456951)) (leaf 99509627953173)) (.fork (.fork (leaf 4243837) (leaf 841863304062557166928214392852)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 649)) (leaf 4456953)) (.fork (leaf 437334549187) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 127007486189767)) (leaf 955748349207967563039883952259)) (.fork (leaf 99516339658901) (leaf 478410187567))) (.fork (.fork (.fork (leaf 58384741) (leaf 464584073995)) (leaf 4301323)) (.fork (leaf 61026049810471) (leaf 1208304440340565946931072008296))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4407723)) (leaf 123710025179351)) (.fork (leaf 647) (leaf 47245819920))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 141304358904033)) (leaf 4440493)) (.fork (leaf 30238247673863) (leaf 683387635040034771392100712452)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 454113813233)) (leaf 123709622509769)) (.fork (leaf 31339638497305) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 87421711769627)) (leaf 141304358985919)) (.fork (leaf 24740152582149) (leaf 4309289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4522393)) (leaf 53778831)) (.fork (.fork (leaf 4489697) (leaf 112705378295877)) (leaf 4571563))) (.fork (.fork (.fork (leaf 42817151055) (leaf 53332287348821)) (leaf 4571547)) (.fork (leaf 4588027) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 35738356146207)) (leaf 140202833862815)) (.fork (leaf 58384725) (leaf 4227345))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 138005287166179)) (leaf 125909315919971)) (.fork (leaf 136905372803273) (leaf 112706183602245))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 881482221023039860632889884708)) (leaf 139103322218701)) (.fork (leaf 44535388905489) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 23641312026627)) (leaf 56138415)) (.fork (leaf 112711552868493) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 4227369)) (leaf 436126442177)) (.fork (leaf 4489725) (leaf 4456873))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 4276569)) (leaf 56351433)) (.fork (leaf 54532587) (leaf 4407683))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 55974555)) (leaf 54876693)) (.fork (leaf 53205321) (leaf 460288582399))) (.fork (.fork (.fork (leaf 54696447) (leaf 4522395)) (leaf 4555235)) (.fork (leaf 18143888236565) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 970595771292620742025836265480)) (leaf 448073278175)) (.fork (leaf 112707257344069) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4571585) (leaf 132506252353737)) (leaf 24740957888517)) (.fork (leaf 121509793341517) (leaf 4571565))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 85222151577731)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4473267) (leaf 42414448713))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 46173003905)) (leaf 31339772813337)) (.fork (leaf 58384761) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 105014032031887)) (leaf 127005875314855)) (.fork (leaf 99509359501333) (leaf 4505999))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 931005867666333557036501762104)) (leaf 827006209390692394298373619726)) (.fork (leaf 141304358772929) (leaf 135805324288227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(monoC true 12 5 (by decide))⟩,⟨(monoC true 3 2 (by decide)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 53385567)) (leaf 54303183)) (.fork (.fork (leaf 123709622493337) (leaf 106115288703129)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 53332287299657)) (leaf 55958169)) (.fork (leaf 464449839883) (leaf 4260119)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 52642485)) (leaf 4440573)) (.fork (leaf 99515801968661) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 4407775) (leaf 58039191)) (leaf 470758843163)) (.fork (leaf 55530505150469) (leaf 124808731320451))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 30239321546759)) (leaf 58384717)) (.fork (leaf 4210971) (leaf 4235779))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 55040553)) (leaf 123709890928845)) (.fork (leaf 58399683) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 119311307448473)) (leaf 4522491)) (.fork (leaf 35737416622125) (leaf 4587993))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 34637770743847)) (leaf 122606218076311)) (.fork (leaf 1129071441495703231432567619656) (leaf 43433863553039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 931005867666333557035696324664)) (leaf 4407731)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4456849)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 470893077275) (leaf 457335431929)) (leaf 55056939)) (.fork (leaf 631) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 1257824460501553204927940493436)) (leaf 53332555767885)) (.fork (leaf 117111747322053) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 4424185) (leaf 140203907735783)) (leaf 732911280207620468745741565960)) (.fork (leaf 473846227747) (leaf 85218258280459))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 1049828770395719859609753681960)) (leaf 4309253)) (.fork (leaf 4473239) (leaf 56711925))) (.fork (.fork (.fork (leaf 4325659) (leaf 112707257475149)) (leaf 140204444672231)) (.fork (leaf 1223161534422098876556561989742) (leaf 140203907735759)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 4292989)) (leaf 39035280089091)) (.fork (leaf 25840603750407) (leaf 470624609051))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 4309321)) (leaf 476799378221)) (.fork (leaf 940910596906454227163330347068) (leaf 4292929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 136904298930391)) (leaf 645)) (.fork (.fork (leaf 7194383321030331514884) (leaf 585)) (leaf 58384727))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 53331750395921)) (leaf 4596271)) (.fork (leaf 58384693) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 56154801)) (leaf 639)) (.fork (leaf 1247920940039705221736103870584) (leaf 4571545))) (.fork (.fork (.fork (leaf 4538779) (leaf 4440525)) (leaf 463241732871)) (.fork (leaf 747768374289135386171611070478) (leaf 432904823479))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 47830836387863)) (leaf 134702322458677)) (.fork (leaf 444985893593) (leaf 4424141))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 48934106112023)) (leaf 85218258313243)) (.fork (leaf 136901614297269) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 46574649350)) (leaf 629)) (.fork (leaf 4235779) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 4456959) (leaf 66528305913909)) (leaf 812149115899509319876720771140)) (.fork (leaf 792339658304644129070137081888) (leaf 132504104607917))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 16084238292916330507)) (leaf 464718308107)) (.fork (leaf 4571573) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 4227393) (leaf 34636696870927)) (leaf 4325755)) (.fork (leaf 141303956250817) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 66524279136309)) (leaf 4260161)) (.fork (leaf 53330676293663) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 54843921)) (leaf 4268551)) (.fork (leaf 970605443289509498214958530568) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 50064736314)) (leaf 69823350956063)) (.fork (leaf 136905641205941) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 476933612333) (leaf 106115557138605)) (leaf 455590388467)) (.fork (leaf 4497955) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 130306155323469)) (leaf 114912858317001)) (.fork (leaf 132503030833297) (leaf 792339658304644129070137147424))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 54499815)) (leaf 85221614641283)) (.fork (leaf 114912724033613) (leaf 1158785629216065251710269030484))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 1025081454921766890906921844766)) (leaf 58186665)) (.fork (.fork (leaf 130307497500845) (leaf 53975463)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 4538837) (leaf 140200686117047)) (leaf 53942691)) (.fork (leaf 448207512287) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4243717)) (leaf 693292364427837485998026178568)) (.fork (leaf 990414902064898750246514917392) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 643)) (leaf 4227357)) (.fork (leaf 138003407855771) (leaf 452637237995))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4473305)) (leaf 124808194449539)) (.fork (leaf 461496689413) (leaf 106115691389111))) (.fork (.fork (.fork (leaf 55450203) (leaf 72018481422339)) (leaf 4424093)) (.fork (leaf 70927023611969) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4211019)) (leaf 51944013910)) (.fork (leaf 443643552467) (leaf 4243813))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 633)) (leaf 35737416605713)) (.fork (leaf 56531679) (leaf 119310501748873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 48934106603545)) (leaf 4497955)) (.fork (.fork (leaf 51407077454) (leaf 4473257)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 4292893) (leaf 30239724216359)) (leaf 250)) (.fork (leaf 121509793800269) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 127008828350631)) (leaf 136904835801289)) (.fork (leaf 1079557465668652625655670014100) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 4571561) (leaf 4571583)) (leaf 72018749874179)) (.fork (leaf 131407143526567) (leaf 4292961))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 139105067032699)) (leaf 57730333810761)) (.fork (leaf 4571529) (leaf 4374825))) (.fork (.fork (.fork (leaf 56367819) (leaf 86322064891931)) (leaf 4473301)) (.fork (leaf 48856629288) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 625)) (leaf 461765157637)) (.fork (leaf 128106594902153) (leaf 817101480593356630685620125706))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 4260113)) (leaf 15976151900248694787)) (.fork (leaf 615) (leaf 137997233135739))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 140200686117023)) (leaf 4506061)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4489665)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 70927023808609)) (leaf 30238650343447)) (.fork (leaf 70927023825015) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 140204444672215)) (leaf 439079592649)) (.fork (leaf 4555179) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 53332555702301)) (leaf 792339655980340863884071403552)) (.fork (leaf 871577492225609516479488393248) (leaf 4342021))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 133605898084451)) (leaf 35736342749201)) (.fork (leaf 141304358985951) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 5021876)) (leaf 871577492225609516479488393296)) (.fork (leaf 99517816021045) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4325753)) (leaf 67627683438675)) (.fork (leaf 693292364427837485998026178580) (leaf 437737251523))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 99517815234611)) (leaf 106115691372703)) (.fork (leaf 1044890913106887354177939357734) (leaf 4424137))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 70925010280481)) (leaf 132505178546321)) (.fork (leaf 469013799703) (leaf 681))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 4325653)) (leaf 452368769771)) (.fork (leaf 53331750035473) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4489713)) (leaf 114912724066449)) (.fork (leaf 57105189) (leaf 442032743119))) (.fork (.fork (.fork (leaf 49796268086) (leaf 836910939368709853920291733522)) (leaf 1178595087991454503742496538716)) (.fork (leaf 1228113899115955198964373258352) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 53332690001999)) (leaf 136905775440087)) (.fork (leaf 4530727) (leaf 53401953))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 141302345474265)) (leaf 970605442699177659059233914888)) (.fork (leaf 4555177) (leaf 4506027)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 141304224686305)) (leaf 4399639)) (.fork (leaf 4432411) (leaf 132506252353743))) (.fork (.fork (.fork (leaf 53565813) (leaf 53332287348761)) (leaf 4522419)) (.fork (leaf 68726792233005) (leaf 100617327796375))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 92919001391241)) (leaf 5014110)) (.fork (.fork (leaf 4325683) (leaf 85218258296859)) (leaf 4538755))) (.fork (.fork (.fork (leaf 54139323) (leaf 16084304263614980227)) (leaf 136905372803301)) (.fork (leaf 120406926319643) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 139103322218709)) (leaf 846815667870933741150711365654)) (.fork (leaf 464852542219) (leaf 4243789))) (.fork (.fork (.fork (leaf 43756789853) (leaf 123710025113807)) (leaf 4456945)) (.fork (leaf 4555201) (leaf 70926889607277))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 441898509007)) (leaf 1247920940039705215139034103928)) (.fork (leaf 141304224751841) (leaf 4522493))) (.fork (.fork (.fork (leaf 4489723) (leaf 990414902064898750246649167888)) (leaf 4358453)) (.fork (leaf 931005867408065628105368862776) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4374835)) (leaf 130304007577645)) (.fork (leaf 141304358969569) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 4538769) (leaf 141304224768237)) (leaf 121510062301261)) (.fork (leaf 80823433846787) (leaf 455858856691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 123709085573325)) (leaf 57645927)) (.fork (.fork (leaf 58384665) (leaf 4407779)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 4506097) (leaf 136904835915945)) (leaf 990414901474535384244131266576)) (.fork (leaf 118208171548823) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4489645)) (leaf 106114751766673)) (.fork (leaf 70926889607261) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 4374827) (leaf 4506057)) (leaf 54680061)) (.fork (leaf 4391247) (leaf 26941189365801))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4473337)) (leaf 57088803)) (.fork (leaf 132506789404841) (leaf 4391243))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 35736342732825)) (leaf 53331750412365)) (.fork (leaf 4210975) (leaf 112705109844037)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 4358445)) (leaf 469282267927)) (.fork (leaf 1005271995260933923337441165334) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 131406606491791) (leaf 1129071441495734758279226654792)) (leaf 4506063)) (.fork (leaf 103915460059181) (leaf 4456895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 141303956250849)) (leaf 457066963705)) (.fork (.fork (leaf 4374801) (leaf 4243805)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 455724622579) (leaf 445120127705)) (leaf 99513654485013)) (.fork (leaf 137997098901619) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 136904835670185)) (leaf 1084509830362490931464203714614)) (.fork (leaf 4243795) (leaf 4276553))) (.fork (.fork (.fork (leaf 4440523) (leaf 53762445)) (leaf 87421577486363)) (.fork (leaf 4432411) (leaf 123709890863261))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 466060649233)) (leaf 55253571)) (.fork (leaf 70927023349823) (leaf 53746059))) (.fork (.fork (.fork (leaf 42145980485) (leaf 68727732084829)) (leaf 70926889394241)) (.fork (leaf 132506789388457) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 1104300550529394713165380698174)) (leaf 454248047345)) (.fork (leaf 58022805) (leaf 451160662759))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 112713163448397)) (leaf 4243739)) (.fork (leaf 80814775779332) (leaf 4555249))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 87, 79, 31] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 85214097530899)) (leaf 1015176725534081272640691126410)) (.fork (leaf 42334217707533) (leaf 4456919))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 4563499)) (leaf 95115071070253)) (.fork (leaf 4227417) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 1084509830141125496230477217846)) (leaf 46843117578)) (.fork (leaf 53008689) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 125909316690019)) (leaf 4309293)) (.fork (leaf 35737953558581) (leaf 54155709))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 124807791796355)) (leaf 45501833335)) (.fork (leaf 4587981) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 57728185999399) (leaf 1010224360840251973481320742936)) (leaf 118209782210711)) (.fork (leaf 935920755438411884356153589818) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 53328528744465)) (leaf 445254361817)) (.fork (leaf 4588017) (leaf 1104319288916514748262167855166))) (.fork (.fork (.fork (leaf 55614063) (leaf 4407695)) (leaf 43488321625)) (.fork (leaf 35736342732817) (leaf 4555259))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 53332555735117)) (leaf 99517413531813)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 33538661785629)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 4424189) (leaf 673482905652448238364382052364)) (leaf 111610833232003)) (.fork (leaf 114908697059465) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 57072417)) (leaf 69827243532351)) (.fork (leaf 127008828317795) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 693292363247137775041065943048)) (leaf 136903762026697)) (.fork (leaf 4276533) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 762606125262424593148619816980)) (leaf 70926889607285)) (.fork (leaf 1010214688548219814063071363096) (leaf 55777923))) (.fork (.fork (.fork (leaf 51809779796) (leaf 58384737)) (leaf 4456943)) (.fork (leaf 747768376060085868192602570766) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 123709622460617)) (leaf 121510330736837)) (.fork (leaf 45636067449) (leaf 4456897))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 135805726941411)) (leaf 141304224751809)) (.fork (leaf 86322065793051) (leaf 66524816023605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 478275953455)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 4276503) (leaf 4555257)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 85221748859011)) (leaf 1049843277800734667185996464168)) (.fork (leaf 713101823203226734181224742928) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 53286355050)) (leaf 4325661)) (.fork (leaf 14844279480323) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 122) (leaf 29139004465157)) (leaf 58384669)) (.fork (leaf 4424149) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 841863304062557166928214507588)) (leaf 70926620958785)) (.fork (leaf 1183538385630951721292142985310) (leaf 4358465))) (.fork (.fork (.fork (leaf 4456857) (leaf 4473303)) (leaf 34637770743823)) (.fork (leaf 4424129) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 42334217674757)) (leaf 4473241)) (.fork (leaf 122609976598687) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 4440533) (leaf 56515293)) (leaf 4325657)) (.fork (leaf 4522421) (leaf 132506252353741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 673482904471784551806394269704)) (leaf 29140078370853)) (.fork (.fork (leaf 54663675) (leaf 56924943)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 140204578889967)) (leaf 56892171)) (.fork (leaf 1158785629363652716749034520660) (leaf 87421577519247)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 443375084243)) (leaf 114912455172233)) (.fork (leaf 44) (leaf 133))) (.fork (.fork (.fork (leaf 48453926946) (leaf 57629541)) (leaf 46440415236)) (.fork (leaf 101716973658265) (leaf 4538781))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 55531042054213)) (leaf 52822711)) (.fork (leaf 58203051) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 4440501)) (leaf 136901614280857)) (.fork (leaf 53959077) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 688339999733990169691568619526) (leaf 123709085556937)) (leaf 53330676293649)) (.fork (leaf 4211071) (leaf 58384765))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 141303419248833)) (leaf 673482905652448238364382052360)) (.fork (leaf 732911281978543928618877485064) (leaf 4342045))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 101717107974297)) (leaf 4210987)) (.fork (leaf 53330676293661) (leaf 4342113))) (.fork (.fork (.fork (leaf 4260137) (leaf 56875785)) (leaf 4571537)) (.fork (leaf 4260169) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 438945358537)) (leaf 4276521)) (.fork (leaf 4571549) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 4391269) (leaf 137997098901595)) (leaf 41877512257)) (.fork (leaf 68727329169461) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 134702859460661)) (leaf 53331750412361)) (.fork (leaf 575) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 69823216607263)) (leaf 123710025162911)) (.fork (leaf 130) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 469148033815)) (leaf 58383297)) (.fork (leaf 136904298930329) (leaf 732911281978507899821858521096))) (.fork (.fork (.fork (leaf 970605443289473469417939566600) (leaf 7129)) (leaf 136905641074869)) (.fork (leaf 35737416605737) (leaf 100615985504407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 713101823203226734181090525200)) (leaf 4407759)) (.fork (.fork (leaf 107211712913411) (leaf 871577492225609516479219892256)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4424089)) (leaf 101717107974313)) (.fork (leaf 29138736029701) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 35736342749209)) (leaf 61026049810447)) (.fork (leaf 64328477483107) (leaf 4456863))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4268551)) (leaf 106114751766697)) (.fork (leaf 4506001) (leaf 50467438656))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 57809787)) (leaf 98)) (.fork (leaf 812149115309177476872504115208) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 4325757) (leaf 137996964618331)) (leaf 18144022437905)) (.fork (leaf 53332287348809) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 107212249784323)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4407767) (leaf 466194883345))) (.fork (.fork (.fork (leaf 40132468775) (leaf 1158785629363652716749034913876)) (leaf 57269049)) (.fork (leaf 4391241) (leaf 1084492905179650891422031331382))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 53331750363153)) (leaf 68725718556749)) (.fork (.fork (leaf 4292909) (leaf 140204577906811)) (leaf 5021748))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 4571575)) (leaf 4391251)) (.fork (leaf 110511187435657) (leaf 950815326183454880137596502112)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 4522453)) (leaf 136904298930377)) (.fork (leaf 50601672770) (leaf 4522487))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 120406926254107)) (leaf 132505178595473)) (.fork (leaf 1059748007188411278803332268172) (leaf 62129722662957))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 26)) (leaf 66526426865737)) (.fork (leaf 457201197817) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 53332287234073)) (leaf 473980461859)) (.fork (leaf 56908557) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 43435608825863)) (leaf 141304224555201)) (.fork (leaf 641) (leaf 4276531))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 132507057823917)) (leaf 4342019)) (.fork (leaf 4210967) (leaf 54712833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4374811)) (leaf 4505993)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 138003542139035)) (leaf 172))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 58219437)) (leaf 52231030431771)) (.fork (leaf 130303739076653) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 45099130993)) (leaf 35737953542169)) (.fork (leaf 1049843277800734667185862017064) (leaf 56498907))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 69827109511223)) (leaf 14844816416771)) (.fork (leaf 85214231748619) (leaf 53328528793617))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 1109252612881106658073752371264)) (leaf 53332690001951)) (.fork (leaf 70926621024345) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 435992208065) (leaf 117110136348821)) (leaf 132506789159081)) (.fork (leaf 655) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 4538849)) (leaf 4210999)) (.fork (leaf 53332690018391) (leaf 4522489))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 1228113899115955198962762645616)) (leaf 4506089)) (.fork (leaf 4424161) (leaf 123709622395033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 84122774184073)) (leaf 46732801122309)) (.fork (leaf 623) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 4563499) (leaf 4407755)) (leaf 4596271)) (.fork (leaf 123709622509721) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 140202833862863)) (leaf 4588001)) (.fork (leaf 112713566101581) (leaf 44025258081))) (.fork (.fork (.fork (leaf 4292987) (leaf 737863646672391243276268879882)) (leaf 55433817)) (.fork (leaf 437603017411) (leaf 136905775440055))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 4588003)) (leaf 443509318355)) (.fork (leaf 57662313) (leaf 105015642742935))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 4366867)) (leaf 25839664226311)) (.fork (leaf 4424105) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 67627817787491)) (leaf 931005867666333555936184696888)) (.fork (leaf 53332555767837) (leaf 4456929))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 732911281978543932467369508872)) (leaf 440690401997)) (.fork (leaf 66526426767385) (leaf 4391293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 648721082183211673325238550535)) (leaf 54494462076)) (.fork (.fork (leaf 120407060602907) (leaf 473711993635)) (leaf 55024167))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 2163392811492445440261135065858036871672676356)) (leaf 103915996995637)) (.fork (leaf 4358441) (leaf 4555189)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 66526963769429)) (leaf 127008023060679)) (.fork (leaf 4292907) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 4571523) (leaf 66524279119897)) (leaf 1129071441495734758279361364040)) (.fork (leaf 121506572230797) (leaf 134702322327605))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 708149458509379421723259224078)) (leaf 44535388905541)) (.fork (leaf 673482905652448238364382035976) (leaf 43085619283))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 138005018534011)) (leaf 53332287332425)) (.fork (leaf 85214097530891) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 87421577420827)) (leaf 47833655336967)) (.fork (leaf 1143928535577249675705230868558) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 57056031) (leaf 110512261243017)) (leaf 119311441764553)) (.fork (leaf 4309265) (leaf 53614971))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 140204578824415)) (leaf 52229017165851)) (.fork (leaf 47834058006599) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4571571)) (leaf 1054795642494563965795006758954)) (.fork (leaf 68727597867061) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 55630449)) (leaf 120407194820635)) (.fork (leaf 53332689936415) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 47380054034)) (leaf 97318390243373)) (.fork (leaf 135801968320663) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 4358523)) (leaf 56171187)) (.fork (leaf 53795217) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 68726792429613)) (leaf 69827243728959)) (.fork (leaf 46734143692805) (leaf 133606166782051)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 767577834835439091427274276902)) (leaf 673482905652376172523805573128)) (.fork (leaf 439213826761) (leaf 463107498759))) (.fork (.fork (.fork (leaf 53017886822) (leaf 140200551833759)) (leaf 136904835915977)) (.fork (leaf 139103053652125) (leaf 58384687))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 1188499817268455151218130681952)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 4276601) (leaf 49259331630)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 53598585) (leaf 4342041)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4424133) (leaf 12645390409731)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 57990033)) (leaf 4342049)) (.fork (leaf 140204578660475) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4465183)) (leaf 4522465)) (.fork (leaf 665) (leaf 48933972287513))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 990405230067978467210733617168)) (leaf 121509793849421)) (.fork (leaf 4391295) (leaf 4440451))) (.fork (.fork (.fork (leaf 57285435) (leaf 121510330736797)) (leaf 671)) (.fork (leaf 583) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 72019286745091)) (leaf 822024830477183337389646970892)) (.fork (leaf 66527500738601) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 44964896879) (leaf 119311441666201)) (leaf 4211007)) (.fork (leaf 58384647) (leaf 56695539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(monoC true 22 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 43891023967)) (leaf 137997233119347)) (.fork (leaf 21441483431939) (leaf 66528440295513))) (.fork (.fork (.fork (leaf 58384681) (leaf 1109271653573455062323789299776)) (leaf 103915996749877)) (.fork (leaf 1188499817268455153417153937504) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 97318390276241)) (leaf 4407719)) (.fork (leaf 4374789) (leaf 57826173))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 4571559)) (leaf 435857973953)) (.fork (leaf 4243763) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 40266702889)) (leaf 58006419)) (.fork (leaf 34636696870935) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 113810124972175)) (leaf 53582199)) (.fork (leaf 140204713140347) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 62126769446957)) (leaf 66526426882133)) (.fork (leaf 4374813) (leaf 4260217))) (.fork (.fork (.fork (leaf 4424177) (leaf 1262776220732490710621275799678)) (leaf 68725718491165)) (.fork (leaf 1010224360840251973481320841240) (leaf 42280214599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f22606c9ab1791302e3338bc898130c1c5e44c078fc22f22602c69b03a1300e32585050ab21cbc1268895029620e4462841300e530063e182a697ff0f942074bfb80262fb61ba84ea97772eec5db89fb0066159c16982e104b605d43548bbe97d70d6c57f8afd17d61d2c4d7857f14722f6c33e8bed09652ff645586650a362fd45b4858508462ff45db89fb17762da45b3825b02ea2fcc3548321177e10d417083670ace118c13b812517f52ff616983a5157e0b825fdc4e303dd2fd64458b6717e92fe6134874716aa2d644484bf791162fd647d81ee97e72edc4fd8adf15b6096c0ba86a917792fc64c98bef8afe27425f6c8f107e12fae5ec835b015e1d2c35e857f0c162744590823917c92fa62e3858508462afc01983a504ee0b840928b6509c607ba5f3c9310c020a325f2c96117ca28bc51888d5096601f422d4be5976a2214075879500fa235451a84b2979b2edc4fd825b02ea1aa45e14be397be2f645f1850d132615fc42180af178a274411c807d179a12cc5318b1b05112f36329850d132615fc057884317992f8e5ec8bdf108614340578a6714da2f861448b170c152f7e3298bd983fa2f76402823912c22f6c5ee8a31146a2f625eecbdd05661c544028329047226bc03e8afb09652f76075845b110a2ed451788d497b728cc51b8bd9976a23545ebc79511092f5616983a508452f4e20c8b23163a283401885f717a3182c5318288979f0fc42594bcd8c162f1459089d1096608e403e4bcb847601725e3c95d178d2f263138bc78e62100a5e2cbc514c629ac1448b19135d2f163058b17163e0a2453289ae97872e4c5cb8bc1881e2b5c39f4bbf95b22b745dec40f17221cfa5ddc9851773245c5dbc9fb06892ed634d859a97671ab42964bb1869214b25d7c82f0a592eb60bc852c9757246c2964ba98bd214b25d3c25d0a592e9639c852c974707a42964ba1806a14b25cfc9c30a592e76112852c973714b44a781aa973314b414f81aa972f14b422481aa972b14b443681aa972714b40d881aa972314b41bf81aa971f14b4210877a971b14b4059877a971714b44cc877a971314b432c877a970f164430b4b85841a185a5c1c3c90c2d2e06029861696ff279c30b4b7d915a1dea5bdc5710ef52de60f8877a96ef0eb43bd4b7580761dea5b9c9cb0ef52dc633a877a96df1fe43bd4b6d89a21dea5b5c6cf0ef52da63bd885d088d2d9e3bd828b088d2d963bd876f088d2d8e3bd89b3088d2d8629681c901a52d7e296838d01a52d76296801901a52d6e2968a1701a52d663bd878506f52d5e3bd844d06f52d563bd80dd06f52d4e3bd887306f52d464ba8616969f0bd430b4b4d8faa185a5a5c4a30c2d2d260938616968f22fc30b4b458b0e185a5a1c3a70c2d2d0630b831705352cfe30b84c305352cf630b814105352cee30b85af05352ce630b83e305352cde30b806d05352cd627080d2966705740694b3191f2034a597c5c501a52cb638d80d296570e3c0694b298866034a593c0d3134e219a592c0d30606219a591c0d3095e219a590c0d3119e219a58fc0d30b26219a58ec0d3041e219a58dc0d30796219a58cc0d300aa219a58bc0d313d2219a58ac0d30f160dea589c0d308a20dea588c0d301be0dea587c0d310f20dea586c6bb0c2d2c2e1ac86169613210430b4b0786f6142c0694b0586f6061c0694b0386f624ac0694b0186f617d40694aff86f6231c0004afd86f6081c0004afb86f60f0c0004af9891606aa57bc56f03552bd60f681aa95e727240d54af1863a06aa577c95303552bb615181aa95d71e0c0d54ae9889606aa573c1ab144e14b2572c1ab0daa14b2571c37303552b860d589470a592b7e0d582910a592b760d5843f0a592b6e0d589bb0a592b660d583130a592b5e0d587ed0a592b560d58809088d2b4e0d584dd088d2b460d588f7088d2b3e1fe829a959b022c14d4acb92de0a6a564c7a705352b1e3048446958b0a1c2234ac38ed6111a560c4470b321dea55fc44704a21dea55ec1ab0252219a55dc1ab1182219a55cc1ab0b12219a55bc1ab0402219a55aca0b05352ace47f829a9563173414d4aaf8e460a6a556c3fb05352aae318829a95530b1414d4aa78f460a6a552c29b00e2185a551c29b12a2185a550c61b05352a7e14d82a10c2d2a7614d80d70c2d2a6e14d85330c2d2a6614d81b30c2d2a5e14d80090c2d2a5614d80cb0c2d2a4e20d829a9523145c4334a8f8322219a546c93510cd2a2e3028866951309fc4334a87885e219a542c0bd10cd2a0e4d08866950327844334a7f8d1e219a53ec33910cd29ee433872901a529e6433808901a529de433896d01a529d631a886694e7219c3d280d294e3219c07c80d294df219c2aa80d294db219c1cb80d294d7219c01280d294d3219c50180d294cf219c1a780d294cb219c41980d294c7219c28080d294c3219c258800094bf219c098800094bb219c468800094b7219c2cb800094b3053c14d4a5791d60a6a52ac5b90535294e119829a94a31c3414d4a4f87d20a6a526c00100ee219a525c00112b2219a524c0010c46219a523c0010556219a522c4e50001290e2e48000948308fc0004a3f8e3e000251ec00111420dea51dc1e7000128e600087f106f528de00088df06f528d600085ad06f528ce00083e106f528c6000806b06f528be000894d06f5) (ReplayFast.packedGroup 6 0x20ac2064bc389f6096c16986bf074a11fc170840d0bca20ac5e14d9399ae171c23183670cca10d428d83211116364c38e4d8d996e363269cc53d1a7134de0d08d3697772eec00d4bdf84aa2f7a5e6cbcd050534ee69d84e29b4f19841ba8218977b13ec5de4d8f9b1e227a6a3c99b141e0b8268bc1f30b6e114c1b887710fce0f642798d171a8e0b34385857f0aea0a9c6848cdf17d5369600184a10dad368e1538da18aea1c2a6cfcb89171a0c6a689cc8d170e2f1c4528d1305b236761ba856c9b3720646ccc4a10005365e66086b515e607726cac3a51ae1364e5ca8b9b081e0b8445585e50dca11fc507899a9b2320e42094d8f8e7e20ac39b4d8d95a22b4c0024d8b817e362609b837c962b32d458a4d179a2e2f7a6c3c3750cc135de56e8b951732103c39f8d7711552efe27d840d0bca20ac5df4d8588fe2ef620685e510562ef26c1c27d0c85360665786ec9aeb0dd44b54cd799ae0b845c988ab0b0a35d42074d7f859a1af26a0cb9b1a820b826bec4ed08dd35ee3dd86f69aa71ac46a94d7984fa268a6bbccd30b0a35d62f2842308fe1afa6b9c6e50e3935c621185849a2b34544a24d6f991a22925edcc5f17b535b61eb8d6b87260b1a6b4c2cd0272359e03185e09acb04e46b1c063122535864d489ea979b286c5ddc2bd02be34ee69d827700662eec5e682d29a9f029441c8d4f1129357e35887429abb10641ad82cd1a8b35142f04d5b8d620f346acc5d908dd355e69686609aab1ac41cc8d5297ef2fdc42980389aa7099c0394bb9874a2ee40514d5192661f4a6a7c5d9121211bc0a586b11a96099c15280729a9b145434a4d4b938e2f243394d498ee21f9a6a3c9930a1a11dc4898d4580c621d409c878d0a4a10e26a1c4390272018a6a0cb95081e2f564558bb717aa161268bcd1704a92c5658a8b5916be2e340da4d3f928a34f639980c90b4627d269dc125115534e63078d37936a086c350840517bd34d666884770e6627d42d180c9128a038438581f30aea16dc229878d06e214943b884390fce04e41ec806302e217844c082cd00621af420c8993023e15fc5e288f1179e26bc4e882391a120a9a699c895107134c628a81ac9a5f33b43654d2d86ea22f2695c4a1024534a662f81a69a4f1c3c09b810c9a4b21d40de878d10c1347e68f8a2f11aa116c5f184770e6627d42d180c9128a038443a4d2395ca0f92690c16f1506093a68fcbb5110a03ac5f184770e6627d42d180c9128a038443a4d1d99be26ba68dc73310ea27d407085a3128a032268cc57f0e960a2268bc9f50b4603244a28d1581c221d2673cce71459344e65b82a5118a31640a24d1186fa341c0cf4d0f9a0222f2686c9330e9d342e1c1813711ad2f6e6428864979f28e45e78bda978b0d6c33e83b70afe264c3a586bd1789342657e8be49a0f24cc0e14d0596160c446818cf50519340e5858b8708b20c443e84d0186ea28b267fc7bb132933f609184a10b3d33ee0e68889133e1bdc2784cf98726101a67bc933070533d64ca87bb144933ce28a853a99e319bc3e84cef860233b63dd81ea99d71bdc46b899f126622241c181cd18d2181a674c66119cf0dd40094ce5870e12840064beb95fe2bf44d78a3914d62f6c2598beb07e22f1447886bd19c619f25f8ca6314ca182c4d786bd17e1338e4c9857e99c32f6428684770335337e4e8823897bf066c44d818917bd337620782e1176e336e16983a499b3334c39f4cd784b60b4c1d284230b0a22aa66ac47f0bca103a669c9fb0d512ede5db817497732ee404f4cd190862f7a5ecc0af17b12f7645d8bdc999f1a6c4874ccd813225e2665c63d059533263d78472998f03fc44b4cc58abe077a661c39f0059330650486b6997f0d5c41f4cbd8a12060a65dc9290be532e61348746996f10540554cb5931a193a659c2e70f9132c624a8118995f0ec40204cad939a19e2655c3250ffd32a626a8152994f23b42dd4ca5846e1c4a651c3ed00f53286073887e993f15040e34c9d942a1b0264dc35f109132664988600992f09ec3ad4bc7831a2f1a64ac5fb178d324e13a8bc699231d545e34c8f8d361c1a646cbc70802185a645cbc7012a185a5a8cb51178d32262ad8bc6990f076c5e34c8587362f1a641c029178d32065028bc698ff1acc5e34c7d86aa2f1a63dc83b178d31e62838bc698ef05fc5e34c75855a2f1a5e4cbc70f1e2f22639cbc708aa2f22638cbc701c62f22637cbc710f62f22636cbc70a7e2f22635cbc7038a2f22634cbc707122f22633cbc7002a2f22632cbc714222f22631cbc706ba2f22630cbc70a1e2f2262fcbc70816185a62ec69b00e9316e4ab8bc698b3187c5e34c5785522f1a62ac69b1171314e34d857c98a31a6c1da4c4f8d3612a41bd4c4d8dc22f22625c3bb179131260248bc8988f27545e44c458d022f22621c32f179131065e4802f05352ad655a8bc8987f2f2435c829a987b263c5e44c3b8ca22f2261cc2e9179130de3e58bc8986b125c5e44c3382362f22618c8b5179130be2bc8bc8985b07dc5e44c2b87662f22614cbc70d862f22613cbc706c22f22612c84b1791308e5e48513178d30865e4875d178d307e5e38429179130765e480b9178d306e5e482f9178d30665e489dd178d305e5e48271053530565e4874d05352a4e5498bc898272f241428bc6982310dc5e44c0f818a)) (q (ReplayFast.packedGroup 6 0x2c5c53b8d0904722bfc57e8e5f199a2fbc385803f0c9614142ac80930d2e2c7472a8321060a22ac5db82d31b62214c01c851b135227ac39788951072104c052824d1276373c320847f081a2da45ce85b105fa1f743688b17197a2cac4af814b17fe07cc2db8dcf08fe342411c8aff15fa2b5c20788750bca1e3427d8525129610e409c819b00c6357469a85e1023e182c1668e230c4a2fac4e8849d197a33342e18e57197615741ce8409122a03b403986690eda1f345a78be697ff1cfc669882b0bca1b6c2078c4118962b3c5ff4e5f9cb2397c5f7870b007e192c282855901261a5c58e8e5506420c1449d88ab176e0b4c5b48dcf08fe334c2f2840f033636c428d89a913d61cbc44a8839014a07cc2db88750f1a149421c813900c61784166835b1a1208e45f589d10afe1d2c6ae849d15fa2bfc08f8e231882103441586db1382333447488530c822e742d882fd0caa153453b8b5716a62c345c187d1159e19bc7288bff0cd21e1c6108e071562017272fc73f15ae103c43a85e50f1a13ec292894b087204e40cd80631aba34d42f0811f0c160b34711862517d6274424e8e5b0cd22c2472f80ed1cb9397e6668b5916a600ac1ce8cb31976395c6a5814a9cbb073462b876c9cb71e5c48a802a9cb32fbc385803f0c9614142ac80930d2e2c7472a8321060a22ac5db82d31b62214c01c851b135227ac3978895107202940f985b7049a24ec6e7847f16d22e742d882fd075615346458b1714ee34245ac8b5315fe2bf432d880b094a103c0a585e51a96316c27d8cd31976252c39f88750336357469a811f0c16388c3128a070f2e073458486689caf33345aa8b531cae153c44780730146023c2c74e5796aa2d4c2ae839d081224540768073041619a4193876c9cab2c5c56d840f17de1c2c01f864b0a0a1564049869715be21d439f8e5519a624ec2f2847f1b9d395658e8b1b16321f7c18289eb06421cbc537819b112a182c41c80a51a69394e65b8b5916a604ac64a87f497d3118c5f488aa9ca33334620833513b6028c01c8c430cb6348a727c62106e1335e5708adf15b6335a726cca311dd392e666872697b32f641444bd1993a092a71ecac1182a308471e4cd1987e0404554821699c3066c5918b1d08ee33846688bd09a6f038469b4e499aa2070a723ca77041139165ad8b610fa1390e3968c6912e5390639989f50b4603244a280e10b6e23a43c687870a4a30cc6b24e3f93a216fa71ec859183e06ec60284fd057d38ee4c38703154138e62d484ba9c6f1fec1ff4e358fbe27aa719c72f112938c6549821c9c5f30fc619805d08ba0fcc5f04bb997720b82716c69b03f538ae6458c57161a1e4c0e64e0797c2381c1444d33814a1cbc6994e2999622d545ab82ce9c4f123460f864697b732845ed4cf1970633c2712ca6714da2f84081873313ea168c064894501c221d2711c04309b2055c5e783b7135d34365a187d11a1a12025fac5c708c60d9c061821102da0b2401385f1115e1f0c3a182a70d622fd4237851b0bb219941e64e2181d6116c44288d5145e2ed270fcabf19af335c5dfcbd519b12f0e5df8bc29c3b1c641e74e1b8aea08c270cc9f50e652ef65608ca1182a27dc09d8987111a1b346028c2310b12fce23f8ab715762b6c56f8bf3177a190414c80a3188e06ba6cac5251a87350c2f04be186b6264c3a586bd17c136c66d88d9517e9385e5a88ca710ad38565ab8b53170e18a43e84cdb95c22fcc66d82e09c2707cc2db4bef9a3e066a5f8cb51194e24fa5e2cb27164a2c8c58e835b178a2fc44788289179e1d2c5f789ae9c23019c610882497832e645ca8bb784b62edc6698bc09a7f038469f4e0f89420e1a5edc80317b52f2e55a8ca7155230dc2358bca9c1b110c63589489c0b329c61f8e049c171efc30e810e9c1302145c18c9915fa0dac00682fd04fa27cc1c381231286275c64b87651221381e5868c8b14ee1e5c2a380390eda1e4c62b81cc9c0b221c61a859c9c07317c4328ce717cd33a66f98ce917cd341e1c18d0717cd380664e810e9bff32dc5ac8b531a9627c46bdcd7b03d537f664f83dc9bf73264555857702dd37e647487869bef096c3204df596a2181c09988569be72d4c5aa820a9be3323422c8b87114937be17e8a2316d537b65a883f9103a06626f5c171130137a66538b5110ad356e1ba886298030c845e6821102da0b2401385f1115e30043a18bfd1ab52f565c88b97081e2f541704de7879e1c641844d2d9a5a218a6d8cb69157e0b826dacca716a2276c6d88db49bcb10e425c4de39a5600326f0c47719a2182a693cd2718e9377e5f68a1c9b67329c5a884e708b236ca6a0c8ab173616146a084229acb10e46b2836c9bbb0e4c0544d41973235026edcc59118a18da6a0cd4115ae2b6439f82e119a635de1d2825b05a535066bb8d409bb323146a74dd7989628a26e9c4fb1ba5375623f840d1ba717944158bc09b9f22ac5b48b671b9e073a6e8c7d712e5373e55f82e1141e07bc4cd8dcd8dca08f26e5c72f01f5372616a800b15c5371e445851a9b8b2d4465388569b872d4c5aa86ea9b8332dc5144dbf8a2a06e26dec4d30f0d36ee5fa851a9b73332439a4db78bb21eac1164d719ae222aa6dac9db09e136ce2788db19a16181a6d7c8750f1a14926d6c0a3081e2edc3204dab8e1e31d26d4c47f0e7e) (ReplayFast.packedGroup 6 0x37c2733ca93187227da686cc8d15fa2d5c5a98b871a060c44585845904e6343429b8a950c3214ba6c1c14b121222526f8cae516ae2d4c6818df11b061072732c4a10bc5397664e860d00260e1c1ba84a109d6167c4b98b2f103d38be653805d04a6167268bccc30f51394e62c8e5297c32f3c2bf8be1059a066a6cacb6916ce36e26b4cca30f8d2f165a7866f16162f9a5e9cca309252f5e5a78a1d16a20cd47284d3f9a7e1c2c43a81f30aea16dc5eb8bd30f1a08e408f8525178a10e46b4819a97a721d45e9878d1b2a1eca720c3750e89395e44c8aa91c092bbe12182c31cbd396626688950dde1cba703cb1916362f9c67486d117ff313c1c987d897d71b4451283930f7621a42b48b43160a2a542974e23960a14ba710c2b31c4137ae3b887e707b237aa715c02705922f060b68be984222f365e680c306ce2fa41698bc108c638ac2e34d399a7221d2670c367086934fe43a8d3f19c134d634b8d5d8126334e2ac8c018a0a192c6d04bf5829a28f651e8bf519ae3002715ccd7064128f66a08bf49b4300fc3858bee9a3f347c385857515fe0a9a5f1cbe30335347e68f819a97871afc5e1847e97af34241534cdf99be36845eb4cdf95fa0a9a5f1ce2108ee2f8a5ebcd1f03352ed65eb8bb49c4b36c4712857e9b6336c466f8a3d17c936c651c89af176f2edc6d880d312060dea6d8cdb110ce20d40694db1800224841bd4bb7976e36c400085ed06f536c6433835101a52ede069816906f5374e5538ca1152624b461685a49b9f330c17d87d70f5139566658294979f342411c8aff15fa19f44e888f1179e26ba72fcb69163a2e742d888e105fa267c3f18e5f1caa329c1b58c8b162e276c5a68e51127e193465283d09cab397c5f7870b007e192c282855901261a5c58e8e5506420c1449d8dcf08fe374c36d83791382088c38088ab176e0b4c6d8851b135227ac3978895107202940f988e90b6e104c07d824d00ae19045b48b9d0b620bf40d283d707560ddc2a68907162e38845f18d0904722bfc57e87871c562fbc0f988e90f0e16dc6e7847f162e38845f18d0904722bfc57e8cd30bca103c43a878d0a4a10e409c819b00c611dc6ae8d350bc2047c30582cd1c462fac4e8849d17fe33340118e0697ff373c23f8cd30bca103c61f8bff159e39625ffcdcf08fe334c2f2840f16b22d4c5678bff15de109c0a58e571a96028c65d83c1186e13dc3e080729c571cfc43a878d0a4a10e409c819b00c611dc6ae8d350bc2047c30582cd1c462fac4e8849d1c5621d45f788e90f0e33340bd8e069c5738ac61b80a3102630dc72080a29c5711d461f8a770dea221c715876c9cc738845f1847703352cae62382c109ed381e05187931cae39047038cbb05f620543b684cd110e302c42a82dc9c0f330434f84f1130632cc3b9822d0cd2124422e8ab114a6242a720c5b70f1a1ccc4fa85a3019221846138c331c8230d46158c5f16920764295876d037a0bec62b8e0d075e0ffa72cccbd01d2348c625814a9ba7374c2064e5f96d2322c58e8b9d0b620bf41b588ab17de1c2c01f864b0a0a156404986971caa0c84182893b1b9e11fc5db864105a636c428d89a913d61cbc44a8839014a07cc47488530072397c72c8e07165632f42db824d081a2c5c7108be31a1208e457f8afd1cc62fbc05281f311d216dc7108be31a1208e457f8afd09f6334c4e0894b0e7e21d43c68525087204e40cd806308ee357469a8d170bc2047c30582cd1c462fac4e8857f093a38bc72e4e638bca103c56b873f10ea20ac3c6822313821b6c29284390272066c03184771aba34d468b85e10e66047c30582cd13ea388c5f585a313a203242bf849d10c238bc7318ca71ca224fc640864d19061db40de80a301da14740418e269cc721d46208cbd0f0e0ad47318a9b1a46312c4af814a9cc716dc3c6873313ea149421c84b907aa226450f4e61856a2ac41ea8a911cb538be5518b49169e2d341b686691c5e1e1a72ec6251cba39446408c830eda028c0768083073939763128bef014a07cc474870b007e104c3c38c3f056a11d41ea839d00561bd45588cbb120a32cc720866900e619ec6744e51994e181a703ce070aa628047284e07881e1794669873f123a0d34728c78701462d3464186069cb3396472f8bef0e1600fc32585050ab2024c34b8b1d1caa0c8418288ab176e0b4c6d888530072146c4d489eb0e5e225441c80a503e623a449d8dcf0c822da45ce85b105fa0dac6458e5117de07cc4748dcf08fe322c66985e5081e154c500878701462d3464186069ca31cfc48e834d01461e1c6418b4d0c0d39665f7870b007e192c282855901261a5c58e8e5506420c144558bb705a636c442980390a3626a44f5872f112a20e4052824d1276373c23f8b69173a16c417e83ab0caa396472881f30b6e373c23f8b171a122bfc57e8ad7081e21d42f284fb1296066c6ae8d35023e182c71186251cb619a45848cf09ca31cfc6698bff0bca2b3c2074cf196ae2d4c6784e5796b22d4c0a58c5b192a131a5ffc40d16b22d4c669882b0bca1b6c2078c411a4630a4625814b18b6131a72fcccd17de1c2c01f864b0a0a15640498697163a3954190830511562edc1698db110a600e428d89a913d61cbc44a8839014a07cc2db8413049a24ec6e7864108fe2da45ce85b105fa0eac3ee854d1916))) (q (q (ReplayFast.packedGroup 6 0x26f26b1c05b0966235433e8f1498bb304c3dd870918b9323e6548b53191d2fd643a81bd17ea18843694d3790ea34dc0de4e4f90ea2fd47274f17943e0db478b8d629acf287c78b8d669c33287c6f28e189a930db46a483d909e52f7e1b68bdf0192168a6bfc19b1afe182a6f0cde1033537ae6f5819a9ff3066c166835a9a73066c23b850c9b970a243b685f709392f76144876d0e962f725f4c2890bee047a6bbcd7705c1357619084cd1aba26a402b4bbb864200e45dd843499c30c842318ce09ac335841904d359a6a0c141904cd399a609340a54d7d82962fa46be4bc1978218e41164c01845a372c6004e2b854e01cc71589250225386e15387871c3634e26afc2a71abe044a7fbc0310c15363e6c7840e9bef37dc0514bcd979a16542664ff58dde13326c8c0731b2236826e6c8ab1b9a07ba6b9cd7311553fce47d81ee9a7734ec0f74ff18072118c3634a3d8072222c4294dbd947a36f2550c7190b662a82602c71908ca30127f7c71913c93fb638c87e8984b16a41c58c249fd716a40798c049fd316a410f4fe78b5227627f2c5a90d253f8e2d482609fc316a41154b9d826e1fcc5ce4b6b826e14e45b54dab826e36aa5a1c13709022d0a7efc13714553f7625081c116d53f6e25081091685313e250875f189d3f6625080ee9faf12842eb4fd5894200da7e9c4a10ce13f4625086f89f9f128420b4fcd8942107263ac37500f231d27e5c3750176313a7e4c37504913f1e1ba884c9f8b0dd43c04fc386ea09927e0c37501593efe0638881184929d6063881714e9391e06382ff1c8d3ef606389b09f77031c3364fb9818e084a571c97710de2b8a7dbc9770a8630927dac97711c62a82691c9770992348a7d9c9770cd53ec64bb830e9f5f14dc11a8c749f5b14dc3dc8b42965314dc28c8b289f5714dc0c78c4e9f5314dc4d64fa78a6e26fa7d2c5370b413e8e29b826c9f4314dc4934e798726007c73c4f9f872616c45ce4f9d87261d9c5944f9b872606127ccc393126d3e5e1c984be9f2b0e4c4f94e858c8a0b6c7424e8d8c8a0d8c7464f938c8a091453a4f918c8a23327c7c6450bbd3e3632283e69f1719143ba4f898c8a135a7c3c6450aa13e162da838115c53e0e2da801718493e062da85d314e93dfe2da82291a453df62da88c91c8d3dee2da888d18093de62da8a129eef16d43bf4f758b6a0a4a7b9c5b50d053dc63b6826f05dd3dbe3b6841909393db63b6899317b938fe4d78669076e055a710c9af0cd238fc7104f6b8f7623845ce4f698f7600445b54f678f76256c63a4f658f7615a45a14f638f760a045944f618f76197c6274f5f8f7620027aec7bb03253d6e12f8e849eb31fdc6914f5791ca348a7aac1471a453d4e36d8d229ea303645714f4f836e2b8a7a6c53515c53d2e18a8c249e93089c5504f4789822a827a2c12d1c8d3d0e2558e469e831f6c7234f3f8b1a391a79ec5ab1c8d3cee0b28a749e730f7c4074f378f3a301279ac06918093cce0ea8e789e63050c5ce4f2f86322e72796c4c517393cae43b8b6a9e530fac63a4f2791462d0a792c19516513c8e49c8b289e43180c6274f1f908e266a78ec1cf12753c6e41c80a49e33106408f4f178ee20c325efc9f517bd2ed626c8bb49e2b23c45dac3f117692ef664c8661085a004c2914d27996e349c0a24ce9995a33a271ece3d177936ce6608db29a0b32646824e679942399a72dccc11cb537fe6608dfe9ba332746e84e0b993a382a595cccb1655348664c8d209e2733044f84ddb993a376a6ebccb71bad32e665c84829e2332dc0024f0f997610aa786ccc713ad3c2e66386e29e13331c3424f07998e0ef2782ccc100bd3c0e660833e996332c41674f01996211e277fccb10f693bf664e898a9df732644a14ef99932183277bcc9910bd3bd660987689de732ec1204ef199760582651cca3022d3bbe53c880c9ddb326440d4eeb99720082774cca311653b9e64e87be9dcb332c27b4ee3996e131a770cc8b03993b7e66587769dbb32dc3fa4edb996e0c6a76cccc10d3d3b5e660881e9dab32741ff4ed3993a0242768ccc109e13b3e66089f09d9b32e44484ecb997203da764ccad07893b1e65689e29d8b32b41054ec3995a0142760cc9d0c6d3afe656858e9d7b332c4fc4ebb9946055275ccccb0c253ade66580ce9d6b33045034eb3993a043a758cc9d05b93abe66081dc9d5b33042ae4eab99820e72754ccb7035d3a9e66583429d4b332c3524ea3995a0232750ccad12e13a7e65682469d3b32c420f4e9b99821ad274cccc100553a5e64c824e9d2b32b42ea4e93995a1caa748cac110b13a3e64c890a9d1b29e44274e8b993213ba744cc990bb53a1e64c816e9d0b2b9c3de4e83996217e2740ccb10ea539fe65686ea9cfb331c0254e7b9932067a73ccae713fd38be61f8e2e9cef2c0c64b88209ca32d447284e7596ba32fc3a44cd1994e33425f8cb4b17e1391e55a8e4697e732dc5f94e31994238c26e2cc811b89370e6568dc29be732b46f94df5994e37d26cfccb71b3d352e65b8d4a9c1b332c7064e43993a390a62ecb0f18b9301660a8c049a4731046914e1199963842713cc9d1c4d39ce65b886b184614c25edcb4717b5364e55f8d92976f2edc1e94e71995a10240ce89709cdf32dc55b8abb189a216c4354e6d96a232047284e6b998e0cc2734cd0d18e6) (ReplayFast.packedGroup 6 0x41f457d90731fee1c0478c91131562294c74b5117a22e446288dcd431ff1446658b8bcf19c635fc6d78d42a22f2ac45e78e631b5e350c7fc8f6f222e1bc47d98e571c31445e5298d20a22b2d5c5a98b830fd61f42889caff1a1241ae71f8a33146e28e4835511194a629b453587011d1607d410a910f98123732886c8db22152e9e7fc8daf1a85421e5b3909aa21735e47e78b5516a637cc75f82ed18a9442658e8bfd079a356458b8bcf1b7628f455f910916d2441478e8d47163a2ff41e68d59162e32ec5f78b5916a6352c885908f210e3c6c4fe80831c66420c5d38ff4a21732ec5a98b591a96229c58e8bcf1ac238cc78d81f30b6e36bc6a18ff91ede259c6c88fcd16ae2d4c5c1813d0fa144265a080f5210e3dbc6b08ff91c66350c78d8e131b5d2d065fe83cd17de334c6c18f1f9e3e35825d3cc95174d416e55581151d1d2e9e1d58d6b021a3f7c6ce848919162bfc6418ba705a2227472f85cb207e2d0482d4ba799063b2c72a8ba7220f172c72f4a3da20a2d9c7f98a3ca20b2fbc71a8d351c663c7a881cfad152a14dc30c8e22a2032d645a98bc71dc537362908f34a0b73ebc60c905a9e3b3c745b38dcca1ff3bf487ecfe30fc93b2e5ac8b551d9543ee2a288231e0943e65908b1f1ec143de83e8a0d14e229bc534906f1fee2c8458f8b1717ca372c68e50f598163b9a879cabf17aa171a878ccd70b8d43be19683f51e0943b609f8649208e308481650eb80b62edc7d550e98cb6154c7a950e7990e3792872cee12171438e58d8b19189d41be7b7906f17b943865b28d3aa1bf29a45378d7f17b143761d09012975336f46d74ba5974a2ebc7814bb397662ea478150db96463e7a86ccc19171e0dd413c80b4a1af3adc6968e6aa1ab34e46f08f6d162e258c5ec50d39b2238cc3328d61079a34fc6ac8d52a1a3293c50c8d209de737047888ef308820ccc7c58cb49de7370478884411de5433e6bf8bd8980734e46f08b1717b136866018da0a1273fe484950cd9a8e35ca865cc4b2131432622b8eaaa18f1f5c10290c59b063642861c6251d55430661a8eb2a17f30cc80a50bd8316405285dd055010238ea85ccff91a3142de22e83f3216b3fdc68c50b19ff242c2859cde11a72298c5ec50b197ba42ac7b650af9e3228347fb8a6317d142b65198a371ac542ae5318d7e9a6b38d469a8e3321533c6c69f50a793822b3c32d84db1ea6308480d50a58bfe348a851cc4d208d428652b8c111e69375627d8dd4a13f1afc5e18f5319ba427666a8add19b1426e69d8ff0a1333c446eb84411969363e68a8d3c9e3f3c6c8474ae1938213ec7de8cd51bee008c6218f58a0e741cc5708adf15b63c7c6a38b93172e363a84bcf6f1b962c5c7fb5095956e2ae475786df1d59424e7b68bdd162e35fa848ca6f1bc229a458b8d3917b1423e0f98da30b6e42366a29076a117315c760507fa0fe3372844ca6917b241f45378ff71a322f3c6af8d7f0b6e3512843d07d14de3fdc7b68f6f1afe2f3c83dcd431abe41ea842cb0f16222f42841cadf15b642066fb8dad20ff2e4466c4afb9b7a36bc6a18a6f14d2338c83ad0751afd38867108afb0cd219f40ab4afb95f62f9283ece4f1bd541ee2db8daea0f31b440098f9717da37f43fd8bd0a0ef29bc5348be0a0eb3fe458b8d18999f29cc5388bb7042a333a839cadf15b613ec6c25071a0e229c45378a691ff235fc5908b1f162e2f9468c8d1ca0e329c45348ce317b241be58d8b191a3a2f9272eccc11cb933ee53b8c8b19f52ed602d84b311aa26bc334826f0f9e1b745da4e61994e33047304ceb994e2d446754ccf80b6333a836c5c119322ac47028de71035380e5a38ca11c0536d65a68cc11b693c5602d84b311aa26bc1db8f14a0d7016c25988d50cd2010c5da4e37993a31ec71b5069987e329c1d0859ca0cf2a5438c8611136d419660c85a90dce1a2a6b7cae5026e26246b7506389421df471150619832031c461868aa0bf2a5406381a3136d41765c78537125e02d2770ca770a6e0aec770505b971e0e4c21280b4a0b30e4c4348e22a0af3064322804d0d15415654a8645087626da748cc170b6a1b347485053983216d41df868aa0a32b943dd84851add413e5c787bb0eae02d2826c7bb01aa388a825ca770f7622247705049982e06ec7485047982e06a474850459832080c3455043952a0a3c4db4ef594b624f477a504195ca042c6b7503f95ca0b646b7503d95ca02846b7503b95ca190c6b75039971e17f405a503794ee1534770503594ee1e6c770503394ee03c4770503194ee11847704b2b987a2caa688cb471942321c5858c5f193219ec25e88931a220a5a6f6cca71bd9344e57286291a2540be5888c9b05c536e65c58db8a05b2a4c65083daa0572a4c65086faa0532a4c65089f69b032af46c05027956e32f42885025994a026a811ccbd16b616f2810cc9b14ba21c280fcc9b14ba036a80ecc3f194e1bd280dcc3f194e017280ccc3f194e0f5280bca93194227da80aca9319421692809cc3f194e085a808cc3f194e1672807cc9f044140366538b510a3d402e6538b51127d402665283d0a00f32943795005994e2d440cc5003998a0d92800ccbf16ba09aa7ffcc97160624427fecc5f19422192694cca11a513fee6508c5f052d37966508c5f0a5532be5ab8caf16c21d8265accb514c2)) (q (ReplayFast.packedGroup 6 0x47165e78ff91ede30d45f09077238e471480d901d1d6a2a6c23a8a8901fa18ec3d68dc91fc6196c8d38d22a38f04d47d9863b1d6a3a6c312865b1b912a464058d711786252c75589c116d235dc8618a9119b240742a48bd5184243a28e2cbcf1ff22f847b78a91186a40728e1caa9186a406a8e0cc072182247c39d8abf22d946fe60787591e7946f664a810d1fbe3ada8c4ca690cca0f3478d8e331ac22d6c5ae9188a37712946e051b3963a46ca8dccab9156e3aba8a5cbcf20ee42e458e8d6095f72fbc5e78dbd1bf22bec0f98f1b1c66358458e914aa36f45cc8c68daea36b45c45068f1917d23fe458e8b171a863fdc8d9ca6f231d46c66db847b1aa546be61c8eb2a35b301c89e51ab827a370e2ab8d8b9b16370a8d4cc3b202d469e6118eb0a33f38cc6dd8d711786252c5b48abf1aee35045fe919ea34b29b4535822322e2283457f910f176a468e60491a194ae3732887c1971c4d28fe5c38cdc94bb294c111870115fe3a247138a4914ba28fc8878f14a33f467c312845719b23fd45ea868d0cb62ee45008e9aa33f36ec6b88bc3129635045fe83cd16d22afc6bb8eaf1d6a196c2528bd51b0633642c5891d1771467625683351cd5466e0cb8214a3332ea46a151979722408a8bccf1b224236ec6a08bfd079a356455f8e4f1ae22f0c89e8409181e354c6c188c522f146567198dbb1ae22f0c4e082231a822ff41e68b69157e35dc8b88a0d094e13a41e08bb91fea360c61b91931562444c78c8f711fee21546058eb0a32730dc717901b19b2008c5ea51919646463e6b08daf231b38cc2db8f1b03e5334e65e85451e7a303c669518b83e616dc6d78d42a2373c646d7911aa31329446598b590396454c79e8ccd181e3c146bd8d4ea2f7398c5aa8b531d8a3afc4e78cc322f5461e6a981f2a2a727045588a5122a6406a8c2ccbd0a8a3cf46078d82a30735c45e189c116d235dc5328bcf15fe342478c8f6f1c7e301c61a8ab114a23cf480d8e2f15da2efa868d0d11a91460667f86f6a2ff0b045dc50bb9ae22f0c4e08cd717fa0f346ac8e4f1e3638cc6b09087120a06046a990bb030235c45e189c122e22f3c8bf8bc3138230d480d8aa91acd45fe7b78ff72276359a85dcca719762f3c7fc8f6f186a03d404190bb203545f66c38ebea2f73594868cc33202d3a2e4e087011562294c7768a8d1d1640448688c1f1e6945b67d98a69180e30d47be901b1c5e2bb4571517996d2441478e8d471a8645ac4e0917920362a8c5568d49190a273c8b6517996d2441478e8d471a8645ac60f913ca2ef15dc10a517597923ada8b9ccd71a8235828b8ce4f1bd545be6b38a5320b545b62ab8ec89d17292457f8a6b03ea3c52764cb5516a6362c7644e899d122a64745516ba20a3c745e190731ae236bc6dd85b703e63c6c7198d61172a2e646ea51679e3638cc64283cd1ab232ec24483ab1a9a35ac7698bf9139e459a8b4ca511d2d459e6a983471fe945962ff915ea2c7109c8b0cc4b1ea5457e6038a591e7945765678f52a2b72d645a9800d0d963f6c6768c7118e63b728accc39027e2a9c80a818b042a455e6048a57070a3cd28aacc090429454e60f8f3ca2a3406c5568daf1ac9453e5cc8b95229b35dc8a2d14519b942365e7914919c5452e8a58b23211a35828a5cbcf19c636bc6a191499afe298c85c51479b5a37dc8a2cad719b1450e5068dcb1ede45065318ff6a27f2a9c733513d94b2267479e513b9552226480c4e1f8aa60d3489cccd919a944d665d8bef179e398c83b8ff917c23dbc89a907717fa0f346ac8cbb17de03d44b38083227242ec8698d531b7607cc6b88df9178630d489089c11296387c80e5139a20a3c745f78e6316d22d645a991391cc62fbc6b88bc3138244ec6b88bc3027e2ff41e68d591cc62d545ac8b531e36354c7198d831ac2352c4538d79227a126c33d8ebf1986399c6b29125175144f625e8df2a27707cc2db8df91b5e395c70c51399b762afc6b08b4121a6351c7198d4b1e36229c0f98d790b6e37e46d78c35226630746618e670aae359289aca3d210e35c46b08bc31c6604fc78d81f30b6e37e46d7913521a612f489b80b11b0e307466185571aca2ab4733513599762d645a9879f1682352c4538fcd19e142ee5b48b5716a642ec6dd8d71157e2ee41cc8c1d060233fc25e9134a17741dc5f78e6316aa2d645a98d61168238cc6a58f1b114e07cc6bc85b71bf236bc5568d65097a42ea89bcb5716a644d65c187d0a17719ec7624c1d96aa2d4c764849b1d7d44ce09f8e39225e1f9480d4a8f94a63482730ca6d14a62ac461f8e6114da29ac5298ab1187e2a3454781f52032085409a83091f66305482a8aa10c7644ca730ce8f0d321bc44f68fb91f66025c80d8e61183a259485d513392ca3a626c5cd8b1ff544c68828f1d20e6447a895cb69220a3c746a38ab114ee2f848958115113244bc80c83091c3a3a22897c4fb0aa60d346c2512d9ae22f0c3808ab11d2d44ae3808ab1022a3a22894ccdd17721c8464881d920a2449e2948eb69c3f44846dd847515223a6432d8e1ea24b44846dd894b1382406423a8a911d32196c70f5121a24236ea891d11f13822aa458e88991b5e40642db81f31e3638cc6b08dbb210e44862a9834d1c3d447e58e8bc31ae236bc6dd8d338b6e358469981f2a23b441478e8bcf14de) (q (ReplayFast.packedGroup 6 0x1fac8f08dbb1cc635ec78d81f30b6e36bc70c8abf1b76421c8f087eb1af63c6c0f985b71b5e350c7fc8a5914ee35c45e189c116d235dc7318d3d17de2f3c91a8b4f1652489c7348df919ba2aa456b91650bfe336479e84991826307c7b78ed720d212dc6928d4d1c6d48d684387eb23c2299c5328dbb1ae22f0c3808a591af63c6c0f985b72236444c8f681cb1e7a303410a8aab0aee3bb26bdcd71178646fc52c8d4117fa0f345ac8b53230a35ec6c152338586090c8a2522da45a35da918c8031a2d48be7298bb8a45732ec8f090871b7635045fe83cd1ae22f0c1118abf17de2f3c5b48ba91bf2350c0f98ff91e36360c374820517723dbc61e8c071d65384e78d8e131b5d35ee7688d7b1a95478e8f18d24a453235c5c08c911add46fe52c91bea3db444c5559168a25333745c09128a2d345a488951e1a10e2afc6dd8e4f16d235c45e791e123da42e46a1922924162ea49158d66a45b23f44b49144a45733346dd8d71178627045b48abf1aee2aa48c99019177204041618cd8a43b2fec5f352299b762afc5e790b91a8636bc2db81f31e3635045fe83cd1ab235c45e180d116d235dc5a7877316162e0c9148abf1b76393c5e790b91ace1dcc5a78d431b5e16dc0f98d711786270409f8b691aee35048b88a0d15fe2bf45549193177243442cf8f231cd23cb424c921d1dad48a65d4922719762ca47348cdd15ae336440e900b001a383c7e68d2b178a3bec6788e6b12fe15146618691242b36dc90a8d8296532e0c5858773169e36ec6a08b6915fe2bf45ab8b531e463c947078fcd1a563f4477d8d031e1a3ffc3b28b9ca44f2e0c5858773169e2da455f8dbb1ae235dc9138773169e36ec6a08aff15fa3c8c5948e0f1a563f4425b8efb1e1a489476b52279cd2337456b8cd90932207476b8d0b201543465c18b4f1a5639ac66181d921a148960f18ffea447339480552219a2e39aa90ed21d05f6372a90fd21104e5487665d8f1b1b7635045fe83cd1ab235c45e1829913822da455f8d771552470c61a91931c5e2ee466c86e9094e2f546c18d5315da302c90dc9411bad486667d8ed11792086490bcd5b1ca946565a78b0919161e4c5c191f1232a33c290acd5303ca47d64a08ea0a40f2eb476b4a5d864e381a8f6d1e11612322c8438b5716a62d3c3b98793170647c43e8919598e248168818272a40333ac76851579b7635c45e1813f1cc619ec6b28c39154e40540c59157042947fe3b98b4f0fae47ee1938ce8a3c3421c8f09171141a2f3c8fd91ff23ce47849008b17191632746dd8daf0b6e07cc78d8d4117fa0f346ac8d7117861c04586879317061fac8f8913718e209cc67f91030dee2a8c5a68ed1240a2ea465d91951aa547fe68c8be9222647fc8898c9d1b762afc6d785b703e63c6c6a08bfd079a35646b88bc304462da43f591ed1c6635045fe83cd1ae22f0c8b8825914ba444465d879f07223fdc6c18ff50a8a15ec6ff51ed9aa647b48898c9d1b7635c45e189c116d22afc6bb9171156230d48c98e2f17723a2c66c84a71fee12648869206a3db2ea45a691ed19760f042538d831772302c90451ed9b76350457f8afd221a3c8c886800d0b3e402c59a8ed6a3f7421c8f09171141a2f3c8fd908723da45c450691f523e2444c62b8f70a3f742e468c8be91b96444c8ff8daf0b6e07cc72787eb23f6359a905d20b1aed484e1cc8e6b1aaf355c75f52119b7e3b84907cc691ca148367368ba8a4170fe42739144a41330f475952078b3e3b5a902ca5304b23a5a901d10d0b3e3b42900d171162e444c78c8ff71ff2322c6dd8d71178627047278b0d0f262e0c3f591f1226e359c63882731cae440c5a68ba8a3ff36ec6b88bc313822da455f8d7713b6204c5d48bb91562464a8fed1751d8147ee5298f1b1b7635045fe83cd1ab235c45e1870122e22d545ab8aab23f6041412c8db71aa61f5c8fe8dbb1ae22f0c38091dea3fb3fdc08e8ed70b3e399477f8c971dd947ee5558a531b7635c45e187011d2d47e65ea91f7884e3d4a8faca53162e36ec6b88bc30e02393c8b88bcf23e2359c62b8f6f23be3fda8f9c7c51b6d47c65868793222a47be7e69030a3db1fac87251e19b76350c7fc8f1923c2444a8f5c3f909ce397a8f4c18b042947866a18bcf23c242e28f3c8fd12d2397a8f2cc7f1ca1478e6e98d64a3c3350c5e78ce3162e35fc6b88bc30e02398c5298e1923bf2aac8eec1151dd9476e6df8e509d93155c3eb8ec8a1cb2f3c85c8ff91ede315c586879321ca09cc89b4d9b9b363fea708cff50cae38428eccdaf0b6e07cc78d8e331ac22e545cc9138a3af12f473d50a9980236dc85451d594d2387e6d785b703e63c6c7198d61172a387a8e9c9c1227a308c60f901b203a2a6c57c90e9177d47466218ee4a39f02140b18335228d466e5368a6b235e389c604919a9b8710f45a58c7f1b8547365368a6b0446443c8d182149b8719ec6e14e1f9732387a8a7d14f231d472e5368a6b221e085460490c0a3932f3c6b89173178638cc4e08f1b03e616dc6d791191a86395c78fcff91edd300633283cd17de30046db8f1ea34f2d3c5e79171162e350c8d98ff71ede30d489889c116d2441478e8abf1a8e393c58e8665079a35645549069203638bc88c846b0aa616dc84081f317ea3c6c6a98c7d1c660e646b08a7114e645646a4867b1b15) (ReplayFast.packedGroup 6 0x40a2927d23b1b7647849288cc11a822ff41e68d591ae22f0c1bc8abf1c9e2da46bb8bcf249e42e46a18daf175216dc0f9921f0812354c6e18d49247e2ee48c28c3b17aa337466c891d05be31149238ee4a43f36ec55f8bcf249e42e46a18daf0b6e07cc78d923b175247849288b4f1a822ff41e68b691ae235dc5e1921f1b7648ec5e7924f2172350c5d491e124a22d3c6608d4115fe2bf46418e5117ae00343658fc11b3a383c7e68d2b1fb23d7c8d28f62a43f2ee48c28bd519ba33645c0921f197a12946c18bc71ade40f40868dbf241e440291fcb4f15fe2bf46418e5117ae00343658fc11b3a383c7e68d2b1fb23d7c8d28f62a43f47846dd8bcf2172350c6d785b703e635c45e1894b1a822ff41e692471b2d46965a78b6717062c2c3378bc519e23c347358efb073207644bf8c51232f400c7299196a49f36ec8f08cc724a22d3c5b48abf1ae22f0c584924f234a32cc90f8b09162e2d3c6418e51001a3f3491f521f9772461466e83ef243e33c28d2d24f24a22c246dd91e1169e35c45e18abf16d24694927925116122c5c6638b4f190639440068fcd1c1146965dc918519ba2e0492a8cbd234a484481e86cb18d6394292ad1e116d22afc6dd8d711aee2f0c8c28bd519b2247458b894b1a822ff41e69171179e365c74c8083111e18945f08ff71a863dbc6d78c571cda16dc36581f319da3c6c9268d829c1319bc91fccf11c1248fa8d2ccbd0cb6412c66e8bc917024142929cdd31a493b2e7298d829c5332f4252904b18b6360a927cb17247649446dd91e11a822ff41e68d591ae22f0c55f8bcf19c62fbc5b48df9175207cc6a18ff91afe29ac5369231081228642a48d5322ae330c1cc8bb9188a411a8abc66f1706350c7fc8b4f179e2d545a98e6b05e622f46798d87178a3afc3e691571edd48c66dd8d4117fa0f348f08f1b246235c45e1894b16d22afc6bb924f0cde3c6c7198b09169e47846dd8d4117fa0f346ac8d711786252c5b48abf1aee467c9248d8314ba3abc65f8457055e3fd46db8ecb1c51493e5dc918517aa336448e86251d3148c65848cbd094a33c46c1827318b63b82714cd9719b13b2e44e8ecb0eca021c7328e28a493316c4af9249246149166b79034a4933b84244519f9e3638cc8f08dbb1a822ff41e68d591ae22f0c4a58bcf1976467c7578d5308ae47347fa804f1edd29765848bcf0a9e03d46a98a5d1edd48ee8f08b69157e36ec6b88d7717862aa4890923b249204046108cd917aa196c8ae52519b7647846a08bfd079a35c45e19171141a494489e899d237e304c60f8c072492491488d8f710b6e36f464081f31e36360c9268b4d249d49168f08dbb1ae22f0c380924b23d949466dd922b1a8647846b88bc30e0245c45069251170636ec55f8daf0b6e07cc8f08d7117862da4586912317522d349228b4d161a2c5c78d91e11b7635c45e187011a822ff41e68c831ca200343658a1d1f9a3f447328ced17da39dc92992411b6e158c8d28a531556490a8d2ccbb162e3c6c71991e11b7635045fe83cd1ab235c45e1894b22e228348898f191fee467c6a991a51ee2315c027904b1fea32f422b8eaea4a73f3c6958f1b23c236ec6a08bfd079a35c45e187012462360c9298a531556245474b5253a3c2129458b8b831b7635c45e1894b1a822ff41e6917122263c647fb925322e22c5c8898f191fee47846dd8d4117fa0f346ac8d71178628341cc81d91aa638b42a791a521163dc2929ce6b196648f2922cbb9230a33741f79211207a31ac5e492451ca149465f4911314a62aac48a8e96a49f34bc728524da3c236ec6a08bfd079a35646b88bc312962da455f8d7716b22d4c7298bb9230a2f5466e8cd9178e3b7465d88c51b2e10246a9524b922a444a924d1e11b7635c45e189c11552448480d52479e3635648b88a0d179e020c316888f1b96354c6898d82a48b33dc81a52438f8a3a3a920cb0d17062d545ab8b5306823c043e88765247f0fbc72f523d9e36356409e83411aa636dc2a782af1d5d48ee8f08dbb1ae22f0c4e09121203148e67fb8f18a30b196c5678a01230948c65ac8b5318b6325476e5123962e47846608dbb1ae22f0c4e08b69157e35dc66b917122462aa48908ff720323c64080911319b2429c5ea522ba3c236ec6b88bc30e023fe478c911317c2294c48a905aa3c336ec6b88b69157e421c91691e0a46748cc6bb518598863d4a6bdcb9d02192ca67078f2c9c6f2f1c6b751e19b7635c45e191e11c6e46fc6a08bfd079a398c5948e371af632ec84391e11b7635c45e18223157e393c5b486e9040a2ee49048d671ff12ca66c18f1b03e616dc6d78e189c6f35ec84387eb1706478453b8dbb1ae22f0c4e08d4117fa0f345b48abf1aee2f3c5b38b6314b246fc71b8b4f165239a466e8ad722ca336424c9237230a3c6c0f985b71b5e350c7fc8f6f05f61f5c5dc9235245639b40068e0f1a563f5c5e292311cd548de58587eb19e246047814e379b7635c45e191e1237e421c3808d4117fa0f345e78e37197647848438dbb1a822ff41e68d591ae22f0c1118701157e45c45068b690dd208141e08bb924123fe46a18daf0b6e07cc6a992271ee2301c61e8eb29c6f360c78d81f30b6e446c6d791ed244e350c0e590c71ff2457c7b75227a22609648f65209979e3dbc6039208a46b2aa48c94d7ba10e))))) (q (q (q (ReplayFast.packedGroup 6 0x2bdc6788bb91d7a02c46618d871b3a3afc88090c49f83359c85c524da3c235ac204880b1966491c9158dbb1a822ff41e68d591ae22f0c5f78bcf1bf22ea40f98d431e36354c7fc90b9227a46fc8af8c131b063dbc462924d064e229c6bc8df29ad736ec55f8bcf245635c45e18b691aee47849288ccd1ad63f0485c8e4f2476359a6b5d22b24a233348f08dbb1ae22f0c4a58d4117fa0f345f78bcf1bf22ea40f98d431e363fe485c908d1c6644f44ce91bf1826301c74d8e991b063dbc65d8cbf05ae49347fa83ab064635ac5fc5247a456491c0f991e11b7635c45e19171141a487c48a880b22263c645f491792235487e9159251199a47846dd8d71178627045b48abf1aee45c4506921f1a862ea47e08be922262ac48c990a717721c8466e521fa456491c0f98f1b1c66494466691e11b7635c45e1894b0e0235045fe83cd179e398c7fc90b9211a3c6490f913d133a46fc8af916922262ea46098e9b1d32360c7b78aaf197e0b5c9268d651fea0c8c8b3522ba4562c24645925123c236ec5b48abf1ae22f0c8928b4f1772461466e8ba1173e33c4139910318e23b82915d22b1a862ea48918e4f1acd34be23a8cd8a24b1c843d08e5ea45747847fc8f19222624547318a7724562c5c5e78ce31afe44945d48e18a4a347846dd8e4f24a234bc6598915101610242b192311522455c9288e4f1e32359c7fc5157a226359c5858b4d1a822ff41e68d7117862f3c7fc90b9211a457c7b78e6d001a383c5e28efb064e25fc8ab4a91a4a2393c6b391e124a234bc6598dbb15222c2c9279121169e48c45c185490812202c6b88bc3129635045fe83cd16d22afc6bb8bcf1ff242e489e91bf22be474c6118f6f1d5643a465d8cdd1c2a360c8fd8d90952348c48f08d2f101624546dd8d71178645c45069113248e3c645f4911b03e645e67fc915f1b7a45e47b852319b7647845c18d7117862afc5b48b0d24622d345488e091ca231a46358c831772461466e83ef24892a4692891e11a5e245472791131e32359c7fc5231a4a2393c6b391e124a234bc6598dbb161a24549188f192226493c8908b4f162e10246608d4117fa0f346ac8abf179e338c7318d7f1c3236bc54885b7197607cc78d8d5314ba381c6c1832712be42ea927ce6317523862918d2511c9e359c7fc4d2fa4a2393c6b38b69157e36ec6b892511a5e2ee49188e63249e07cc2db8daf1c3134be6978cc7169648c49288e4f190639443658ced1ace47846dd8d71178635045fe83cd179e398c7fc90b9133a46fc8af8f6f1ca6360c78d81f30b6e36bc70c4cc7a4a2393c6b3923124a247845b48abf1b7635c46bb8bc3179e398c85c8e19175244847e052319a5e49449184a3f947e1f42704c00d1f9a2d2c58b8b0b198e3822918ce4f1ace2c5c5e78ce31afe3fe4731923103e616dc6d78e189a5f49448f08dbb1ae22f0c3808d4117fa0f3455f8e4f179e398c5b48e191ace36bc7fc85b71e3207cc78d8d2f1b762afc73192511c3236bc2db81f31e36393c6b38ff91e32444c5c191e11a822ff41e68d7117862f3c6718b6914ee2c5c5868d7f224a36f45a692551b76398c9288e191b5e393c6b38ff91e32444c5e78ce3162e35fc8928dbd169a2c342db81f31e362e0c8f08d4117fa0f346ac8d711786252c6418e51001a1b2c7e68d2b1fa239946768e291cee467c920925d1b6e360c157923d1d5e39ac7658d54a4ab2ee48c2925519ba32f4252921124bd34be85c921f249e26748df915f22d236f45dc8d831ede2a8c7368d2f1ca5497e81e8bc71b0544968f08dbb1ae22f0c5589124a4b718a48804c1d97d2444a927cdbb1ae22da455f8bc323c2461466e8f1b1a822ff41e68d59129635dc5e78ff9217244f44ce91bf180e493c6c18f6f0c5a344c6a94fc1929626748e98e98a43f47848908dbb1ae22f0c5e78f191a32444c4ce9152a36335648d88f1aa48f47845f78bcf0b6e37e46d791211a86491c4ce90b8a48f36ec6b88bc317de2f3c2db8df91b5e446c6a1911322a642e28abcdb71b2148fe67b8e6ca41f2fb4845525d961a2d645a9895f242212246a54ecb979e259c2a78ecb1edd2bd6500891d177d493e6cb8e9b19b228045ea5251a3c233046dd8d71178604fc6a08bfd079a2da455f8e6324a248ec9278a6514ce29dc89e91bf1826307c6038af51966102492e8dbb1a8248fc907525d9772461466e8b8124ba2c2c70a8d831e3636440f98dc30b6e36bc9239156a4bb36ec6a08bfd079a35646b88bc3027e2fbc7318df9175249740f98cc31aa6155c90f4af5a49e47846dd8d71178644f460f8c23133a299c532923b24a22d3c1bc894b1a822ff41e68b69157e35dc57a924f23c236ec6b88bc3227a301c60f8c13237e29dc91d9251169e33046a08aff15fa483c6418e5117ae00343658fc11b3a383c7e68d2b1fb23d7c8d28f6295eb2ee48c28bd519ba33646468b81123a365c74c8cbb0c5a1e4457a8ebd198630746df925d1ca2319c5859102983b2d3c21882f3183a39ac92d8d909c2b2f1c70a86291f9a40ea92ecdbb1a822ff41e68d5917de37e45d481f322ae354a92dc5a71b6d49665c0925799224142907cdbb1ae22f0c09f8d4117fa0f345f78bcf1cc637e45d481f31a863c6c7fc8d831ede32547298c89025612240868d4d1fbe3b0475b8803248f330c90fcd65154e) (ReplayFast.packedGroup 6 0x44649288afb247644b48958b091982333458b8b1d129643245518d2f1ae229743379117223a3a6c5a08cbb0a9e4722864c94b1382494457d923b225a44ac5b491051e3a351c666901b2032308461b911914ba3a6457c91a721012b8e27d9073223e37dc6a18c3714ba445c6bf8b41111e311c74d91c70c76406c80e8a9b08ea348c57151c9a3f647da697c9c124a22f3c6718b6919b635dc5dc914f230a30dc6a18cdd203a35fc5c88d2ea34f2b3c8745119a24a48ea8fccb691ae244945dc512ba25644b691d9251225a2bea5dfc9c1203640646108c3702023d4c8405167878237fa896cccd162e2c749288bcf19c62da455f912d22ce479c0e58549147a35c48db8bc31aee350c8929117138235fc5dc8b41186e311c80e8f5308ea2efa8b3cabf22ce35c48f38a3ca25b2afc666925114ee46d458b8b1d179e338c5b4912d2226479c51e8d71236e2f0c6bb8d43224a445c4e08d7f17722d048c98c37188e2a6c80e847523f23362896ca5323ce44b451e523b957e48ea8e5c67b19d1471662b80d1161a2c749288b5716a61e4c188904b206233ec37b8fcd19761f5c10283371e06340c8fb8b411cbe250445b8c011d3e428411788e7199e3572762c7d71d892f263f28fe31d6148ee5b491051e3a351c58b8b1d24a22bec5e78ce3247635c45e48a3d22562d3c3378a5d222e2d048e28a190812158c8fb8c012396429c88c91a720e644bc7fc8d7f23923dbc09a84b51f6603d47c58f770c7639cc8648cb4a38b441478e923b179235c451e912b16d2351c53b925115f647143378b4f17062c5c58e9251220a3c745e78ce31cc6315c7308cbd07de257c5a08be109f641cc88f912f19aa350c5678c4b1afe3dfc25a91d31c31471688e9073223e44bc8e250a79c9e2c5c5e78ce31cc638646b39219a36635fa8e5c66f169e2e0c5868c57064e39845f383ef0386397c6a891358eca3c328e2cd43226a471288ecb1d24a2445c5a08a3d162e2bec8b88bcf044644746a191b31fee3dbc61a8c0b01ea3aca88bcc5b12be398288ec9c1162e494457d8bcf19c6398c6bf91c92366386252ecb1d24a232f42528e6118b62d0289acbcf1ff23dbc5868a77163a494489a80f512be2d025f0cb1d24a2315c730895f168219bc5a78b1714ee19941e68d5922e2252c5f089c124a219bc5a78b831cc646cc8e98e1897c32f847fb8d431b5e16dc0f98f1b1c66358484a8cbb14b9398658691ef19e1474e5868c8b23a6398a895d25114ee46d457d9113122a294c5b491051e3a351c58b8bcf19c644ac55887011d2d44ae839911f225e350c6bf912b1cc12f265c18b0d24a229dc8da8b17163a2bec8ca91f10f261fac8898bc918ae44543a78cff1ade1bdc72f8f03116e3004082911d1ac2463488b51199552393c58b8b1d24a245c45e789c12392350c8d991191fee16dc7b781f3186a3c6c8348e3317ea35845388a7322b235242ab867b18f2362a8fbc665079a35645f78d53211e434a90fcacf15c147265e78ce31ff235fc72b8f6e9d93273c764523ba4a22c5c57d8bcf19c6398c5b48bc319b6453c4e08d431afe48ec8e4907f227638628e4cb0d196649445b48cdb162e2f3c671914f1a8635fc7fc8bc304462d5c5a991672392487c51e523b96d2336c928914f1a862f0c57d8b5716a648ec8fb8b0920fe472c90c90a718ae45e47708bb904e6461451f523ba4a22da466d8b17179e338c8a78d431afe3fe45e1822316ae2d4c91d8b09239228f4188921ea2cf2c5c5e78ce316d2336c928914f1a8635fc5e18a77236a3a2c88950a79612330453b8b1d24a22bec89a91c4a4332f0c58e8b6907de257c66e8b41159e48628bccc5717862da49288b1d16ae2d4c770827309121f447298aa5170e2d0466e9219989643a28e5cb09162e2f3c6718b6919b649448a78d431afe2f0c4a58b1d0d4612f460090d3055e3a6475a84a5197618b4924cb4124922ee283fcd77069a154c83f51f7962e2f3c6718b6919b649448a78d431afe2f0c53b91b51d16444a90fc793243e2ee48fb8f6f239630dc58489c104462c749288acf0046310c7a9901d084e2a245a08c5b19f632ec71351cb99ba340c6f8827317923b828fbcb6919b62f0c1119251229e350c7fc8b17179e338c6bf8b0906221e4c90f8bb9163a2d5c5a98c5719f63b8410282731682340c3e88c4719ba2a9401191f6a43f1e4c1888b09163a49445e78b69243e3dbc61a91cb249233ec7688b4118d22f2460988d724323acc6f88b9d113a20b46ae51cb9976472a90fcc5705f633ea8e4cbc313822da466d9251229e398c5a7866f170638645848b17179e338c6a18d7f1916494473191d3239143165568c331c5d440673183271006434c6b28aad1866192480b51d3955222648088c331aca3f0662f880317d62f9a91dcb17179e338c5b48cdb24a2453c6a18d7f17861c0453b91b522262ac454751e18f262c3467d52479aee058c0429144a4a336ec6b88b69157e494492391e1220a3c746a38bc302c635ac8e7524d9aee18bc2e591449ad7461466e51078c5e441a915c163010a397a923d247245647847278bcf1ad632cc4058409249a48ec2a48fc11616494466691e11b7635c45e18379129627046a08bfd079a2da455f8d7716aa2d4c89e91bf23a6308c6098c1f1d563d4c80e8cbb17aa337466c8ba10e42)) (q (ReplayFast.packedGroup 6 0x351c8b789c11c3e393c5919171141a2fa457d8aa9129604fc3808b5516a6348c8898b4f212a45c4506912d17d21c049288afb1552348c3379112a12b2e0c8c88ab9156e425474c8cbb1022333484190d1114e426490991f6a13345c45068bcf12ce153c6e58e53168139265e28e491cd545b66b48c6317a1348e5298e9694e329c48c84e1f979e44b485c8d431a32494457d8665079a35648b890891fee387c89d516f96d2441478e8d4722de45ac7318e1916d2441478e8d4722de2f0c6b88a3d1a5e44b48b58d43211a2c8c5e790b914b241cc27d8d2324a245b45a781cb143239a46ea8cd5093248dc2a28b41181e312c723806f0a4e42628b6d25115f645bc5e18d71147a2f3c8968b69220a3c746a3916b1a8642e4846916d155234bc5918a591ff23c646918cb32226489c08291f7180204740e58a1919fa43245338a65180e3d147768feb22ed43267b787d71dae167c6bc917b11b204ec71c87e52191431e7d98f4099fb350c7fc8bcf1cc6309c6198c351aca33f47b74e8ba2b2372a8c9d1591a9145be8b789c11a462da48828f1d1a8e494457d8aa92326350c8db8a3d1d1629a452c9191218e072c6698f3d244a307c8c450c796d2441478e8d4724a23a2c8df8a6315f61c048968665079a45c45e78ff71e32444c91381cb22be431c8a15193a4a22bec55489c1027e1c046918cb3225a2f3c5b490771ff242e48468f19237e2c8c5718b411ac2464c8899227020a47dc6008dff147a35c48c18d771b4248d48bd8bb91b4e0c028b7d12922dd4626666901aa18f431c8c4918a9d17350c9288afb15520a644e0813f225a45c45068bcf1a322fa47459113169e44ac5918e4f177d44ae6a1925115f627048968665079a35648b890891fee44ec666922516b644aa745d12d1a86494457d8aa913821c0461f8a5304b247dc7458b231c9e152488e90111b5e16dc0f98f1b1c6635845388a731dda15dc2b58be09d1745c4506912d17d22f3c68c925115f63a2c7fb4be1842a30547a3511da2e228345e78c27186630d46a48dcb19fb2d247644da799da394a6ffcb2324a246fc5a0813f179e0f0408e8dff197a454c8af8ccd1ede3b5c6d3917aa14b17fc52c8c21183e42947a05119986a404291dc5451e612b8e5918ae29e630c445918b6916b22d5c5a98d4b1bfe229c6ce84991f9a340c7984d2396d2441478e8d47225a494457d8bcf1cc6348c91d91192251348e5e1916b1ae2350c51e90b9211a38645b491051e3a351c6978b2314b245ac6a18ff91e3241cc27d925122da45a45a78773170639a46ea8cd5093217fc56792370a8a2d046078c4b1e82391c691806f0a4e008c84c8df7128247dc25383991dae33f47354a5d8eb2303c7be4d2f92d223f46ea516d95522c8c52c8b69220a3c746a3916b1a863fe427d8bcf1cc61a6437889ed1f6645b47b78b830fd6432461b8c331bee35944098b4914b249447318c27183e30dc6198f7d1bee35942ff875905f6076466a8b41178e435a864cb2314b2441478e907309f62da46a39251203638bc6d48dc9093217fc0118f7d1bee303c17d8b410a8a37fa894ce4f164649448948d6715c741dc8c751299c32398a88cd23b16462da48828f1d1a8e494488c9193236e28f48948b4f24a22bec5548e4f16460a644e0813f225a45c45068bcf177e42e288cd25115f62aa4896923b164634cc380911314a63a5a894ca69231d2efe5df8b0b164649448ff91f7225235847198f1b03e616dc6d74bbf9b9630d48348bf51b5e16dc0f98f1b1c6635845388a73225245648fb8d490cf631e48d5512995b62b7c8e08adf15b62adc55d8773169e393c59192511cd2335466c8499246e15145a089411ce632ec2338ed7210243442cf51c192d223f489c4ec596aa2d4c762514f99b6453a8c9d25115f62aa459189c1027e44b45e78b691a8641dc7fc90b914b246fc5a09193164649448df8b4114b2350c7fc8aa9179e2d645a98b0b0a8a44540588d9d1a9632ec10291c11edd464e51e8d711aee464c5dc91290bfe459479e8f6f182604ac729910119122efa894cd7116d227046bb91931772350c7fc8bcf1cc62f5466c90c51c5e35946138c1f186a3cf47b78cbd025644a25dfcec11a9a1222892ca71231d34ce8b88a0d17d2446c5348d32a23f2f3c7fc90b91e3247b291dcb69220a3c746a3912d24a242347278d43236e28f491d8d66a2d3444c5589168a25749446b08e331e3607cc2db8daea2df44b47278d67211948ee89692510cca0f346ac908913821c0457d9171179e2aa43f5923b1706494457d8aa9225a393c84689c10e0245c45068bcf15fe2bf45a98a6322de226472b8be9222640446e58b0b186635244018bc50da2289467f8e451f3948ee7fb8f191a3229648f68cd3244a333440989692032406c0808c3719b237da669cb5b1ac2334a912cb0b169e2e0c3f59115246e09cc3a78cf31f4a354477d92251e19361627d81d710623612896d12d2476494457d912b157e494453b91b5122a444c58e880b199a2c5c8828f1d179e338c5b48d470a92447c928854916d2441478e8d471016333489290a715522efa88fc4fb20e6447c6a19125222e35fc6fb90a7168244ec4478c47096a3ecc7de8f7f0c76430c7a8512b957e44b491d8ccd162e2c749288afb220a3c745e78ce316d2351c895911915c6) (q (ReplayFast.packedGroup 6 0x245488951419e3246d48a08ff914d246446a150e9a4a243a45918b171a66444c6778b69220a3c746a3912d179e294c88f870113da3ee427d916b1a863fe485c899d14ba3df45a08c231826301c7b78c811fca12246df9110a23f4944874911f15c62c8c58b8e4f1ace494469991131556348a88fd0e9162e398c6a1911f1c313f96729925b1bee3354500924aa2232d347288df502c6375291ccc0d0a423d0e6028f42a1d349448a08cef16d2441478e8d47179e338c87492512282444c5298b69220a3c746a3923924a245048889112a473423491c8e4f1acd43a627d8bc322d635c46a1908d1afe444c529912d24a2398c5aa8b53169a2e0c91590e90de23ec47f291f7027a3dcc6b28aaf235239ac17988bd1b7e3e8c6c38e6d18aa39fa8f6d1ed1d7d3dce5a68c7f0aae3a247284fe59f72025c02c8fe51fc627b47b986991f2229b45868b1d1a863fe45298cc124a2442402c8fe313da2c749288bcf18b6315c5a091d51edd44268848cbd07de257c66a8b41159e25042a784df1d3e3abc0908d80a213350c7fc912d179e398c82586cb1ca239b463f8f6f2212466c6b250e9a4a2416c85350a98cca0f348544d13827a155c735511194a61c0492890a715563a5a91cd2512282444c8b88bcf211a350c8b587012472416c85a51a99cc6330c2ab83991aca46a46fb4c978c5a247475a5125963a4492677d25119de325c5918b171a66444c8889251192e2c8c58b8d33222633bc89689db1a25444651e8d71225a2da49238d12992f325c51e8d71178633bc8968b69248e444264bcb69220a3c746a3912d192e45ac6a1908d23d643a264bccef225a276c8884cef99de2da48828f1d1a8e44b464b924119dd325e5e18d71147a325c1fc84e71ba933be9289141222644b45e78ce31cc62da4677912d13b645a2677ca3d1ae246dc5e18d430e023fe48468d7f19de35949238d71178635048bd4d1399662c5c591912d24a22f3c5b48a530396096408291f71802344c5918b69220a3c746a3912d16aa2d5c08e9135023a2c5c591912d24a2459c6a18b4d1c6e39949045135969a2e0c71b8e51201631ac598881d1dfe375467c90409a2728f46b891b71786350c5a68b831ff242e48df915f16823dbc7368d13001a1b2c69591351ed5410622c90409ccb29a48c84e3797062da400686cb1b7e34ac25b8f0d1e061d9422c8f6aa41349446a18fb314e2393c58b912d22e228345e78e511cda31fc6e58d4922b2359a8b3d251179e41dc85c8cd3237e459c5a04c97a4a22c8c58b8d3322262f3c8b58d43217229447fc84fb16b22d4c64b89ed00b22f2c52e8fe3168248246a5810d19da1bdc7688ed911ea126471b8dd4992f2c5c8b58d431cc6447c70c520999761ba410292091bed49069288b23162e34cc8898a530e0249045718c971d2d490658b87011cc6350c88f8e18992f393c5558d669d13378c7354fb394e64642888ccb324a24504889912d0cca0f346ac9171179e338c888870124a245048898fb3211a49448a0911314a6393c8ef8d66a2233fdc6bf8d43236e28f487490891a32294466981cb04b2457c8fb8f6f19021f5c6da4fb394a6494438091df214d45ee8968c7f0e0249445a68b8322f639440068d2b1cd63ecc8968b4d0e0249445e791111ede3a247368c97092200346008fcd1cca49027d9c55723ed33be5578a8ea2f749441a0917aa2d32da48828f1d22d2351a8bdcc0109223a228b4d0e9211a350c8b590e91c9e42343808d6724a245048899171179e48e468c8ff714a6416a874d12d169a44565868793242209cc88a51d594da29ac4a08c0b0f3e3dec8878214a28345c478c9141236947b66bc800ca47345c4531923923d945865e1916119b92fbe17d8df69797494465e85451efa303c5a04e1f85e639aa8b7cb5b16ba3c0a896cabf225a494457d91051e3a2f3c7318b691a8e45bc70f894b13821c048b78b69220a3c746a3912d24a22bec8b88bcf179629a4531913d133a393c6118c1f180e2fbc8ea9191203640748468ff722862a6c5518aad1e3243a46a4916923b232144018af923563a6420491f697df2fbc70c8e629c3f13ec839916b225e350c85c908d133a2c8c70f8cb3081247dc70c8a591a863fe45b491051e3a351c9288bcf16b22d4c5548e47061212d47de8fed1efa308c6098c0f180e492c5a08f6f19aa2f1c462917b19de3b7270fc99d16d2441478e8d4722d6350c7fc912f20e613ec7318e1f1646267452c9251179e2d645a984b51f663ef47be863b1846304c6078c071d323a6c5a08f6f197e0b5c65d8d5d0646492c5fc8cd50c662f1c6768edc9c3f3864723ca591552406c80c8c21183e04047238f3f1b92492e5678f58a2d3492c8b44bcb97de44b45e790b91c9e359a5f7c9c122de2da48828f1d1a8e44b49288afb1cc634f45e78aa917de29a489e91bf1796304c60f8c07203638bc83491d50aa642046a18ff9211a3dbc5918c891ac22d047198e5302563c6c24481f31a9a16dc76a87fb1a492fbe9288299138245bc5b491051e3a351c896866522e228345f78bcf16aa2d5c85c8be91a86387c5919095196624544058563222630045a7897f14322c2c77d91910da228947078abb211e33e467f8f1b1e023bfc6788e33175e0bac7968ff50c522d0448c8e72a12b49445e7912d2172350c5b491051e3a) (ReplayFast.packedGroup 6 0x2e0c6e28b2316d22d9c5b18e6d001a1b2c6df8e0f1a563f5c7b584b7178a39ac24c88031b9e3b5a904ce652422393c58b912d19de2d2c5a89171141a2f3c6e5920922b200346a48c5f179548166e29211162e44b46778b4b16d2441478e8d4724a22f3c7318d431ff242e452c920523ee2f44928920523ee48445918d4320ee35845e78b1721723fe46e2912d19de2d2c8df8b41161636847b7916522be385465e8a3d07823cc25e8c4fb178635c451e8dc313b635945858b831cd247fc70c8dd519aa3dbc553881d0bfe301c61c900b1efa003409d8d2b1c6d2f2e7ed8a9520c538de80b8cc31cd536861938da119d148165e79211162e350c85c8dc5164644b46778b4b16d2441478e8d4724a229649028bc31ae228f44ed8b831cd2375440e8499201648dc71b800d1b7e15145e590a91a5612dc5a0833b1cd63b5c4a08cc3197607947505205979e484458b8d432172299c5328ff91b8a44b46778b4b16a2398c9029211164649445e78b171a8642e48df8b411b8a44b46778b4b1cc62d9c6408c5917a238645858aa7245e35925e8d211164649445e78b171a8642e48df8b4118b2296483b8cef17a228f466982051e6148167b7915f197a386458591591aca2e0c89b8c5f240938565b48d7119ba2e0c9238e14a45f200c701907917cd2f466778b0b225a32045e79211162e350c85c8b4b1cc62da46b88b83248e2f447288d650d9633b4917522592ce39c2730ca591282153c52e833b1d29377e4018ffa9b8b19bc67750a3959a428a5e8d12d190248446778b4b16a2317c4018beb1dee2cb45988bd11bbe3712917d211164649445b48bc3027e46fc874922f168148466778b69220a3c746a3912d24a245c45e792111cc242347278d43236e45ac9128a3d101610248fb8dc31a92472492892111cc242346a191b7244a28f420491f716d2441478e880b1a8e45ac33283cd1ab242245e79171196644b46778aff15fa32041938f231c1e2f12791c819001a376c7918cef064e44b46408b69220a3c746a3916b12962d2c9288665079a39b466691cf230a36bc8ec85b7218607cc65d888f1e3637cc6c18b9f08613c8e7fb8f231a3234fc8df9200a393450c8af8d191fee29ac53691591acd2e7e6a68ddaa44b39849128cee9cc348445b491051e3a351c9288bcf19c6398420491f7173e45ac6a191c91ff235fc7b78a6b14da45525cfd2512422398420491f71c9e33bc5848cb3225a45c45e78ce32456370c68390a71c122e7c8d99125231e3fdc6bf91931edd39866778e6119de49448a58d43236e465451e514b99de29dc9288bcf19c63fe46bf914b1c663c6c0f985b724a633bc8968b4b179e48ac8ca8e09147a39b46b88f6f24924732730cbc31ae2465451e518f963a29cc8c75253a4a247dc8d9813f225a398c6e18d651c1244b49158b4b24a2398c69e8e51214e31dc9294d07969639b41938d06a4232da48828f1d1a8e2f3c671921122d6350c7fc908d1afe29ac5368e6123923dbc8aa8bcf16d2441478e8d4722d6350c7fc91c91ede49448fb8cef225a38244b38b69220a3c746a3916b09f644b46778b4b1cc644447228c7f1bee359439e919b1fde39c28aaccef16d2441478e8d4722d644b47318dc31aca38248828f1d20e6494458e8d611c663c6c0f985b716d2351c27d912d19de2d2c7318d3d2222391463b8df71a4a020c8aa891f1f62374c8534fef9fde17aa8e4d12d190233bc5b491051e3a351c70491109c8b44b464191071ca1447e4bd8e8c9cc348445b491051e3a351c8b58d43211a2f0c6b88a3d232a33ba908d2111cc233bc57f8afd16a62c2c5c1911f001a1b2c7e68e451ec5447e6778b0b2422398488f894b225a2d2c5b491051e3a351c9289171179e47246778b0b24224944730908d1a8619941e68d592112393c5e79171223e44b45358a6d1ace47144a5912d19de2d2c5b491051e3a351c9288e6d199a473c8c291d90c4a325c75a91f7197647ea8e2d143238a456467551c99fee34644ce915f228639b466691cf1d3632ec31691c899d747dc6e18d48a42319bc6774e3d8c9238f2900cd831e352e7e8968cef16962c245cf9251214e2f3c6718e631a863fe46bf8f6f14d629b490091591ac94806584912d16962d4462f8c7f240237d45f38e5f170e2faa8f7cb5716a60fbc5c387d0973f44b45cf8e6ca40349449008bce973f44b45ab8b5318ae32046fa8e5f173e2e848f787d0a403200c33d8f6f238a47da730ccef161244b45a58b51245638245c1866f201639446338c692206398417983ef1e1a2ec472f51559c4e30bc1b491551d6547164b391cca23f33bc928911f211a350c8db8a3d244b494433283cd1ab242248468d43225a276c9128b5b1ac238cc78d81f30b6e36ba88fccef24a2447c6a191b7147a44b48f5917124a246cc7fb8b0914ee088c5a58bcf16ae2d4c1888793238a48049088ceb1e063dbc65d827308d2340c72f8bb3175a402c3658a1d20963f0c7208c691826318c8178eb3194630bc5fa511f94ee49445e78ce31afe452c7198f1b03e616dc88f5249997633bc5848b1d24a22da41fb879f2491447e92891b3027e44b46778b4b1cc634f491590a71c12394463f8c771aca374c692513f979e398c6e183271aca44fc7b74d33814e1c440978e9ca1d330ec39e901699df49448a08cef21d2)))) (q (q (ReplayFast.packedGroup 6 0x405a874caa721d13c8e8098fbd2091334e6698d6114de36bc8e4cd4320e9334e58e8d4521712f4679890df16422c7c5e84f3196362c645e8d0ad17c948265c38f26a0eb41d4671512997063f6a744caab149e04542a38eeca3bb2aac52791dca44b2b4456a8f82985f30bc1b48efc9fcb414c7c14e61978635c291ccaa7187242f26d0cffd05da3792917c4bd18fe19ec701515f958a405a810ceb31dfa25548105077985e147477e504b961a316c4af904aa1ff221c28e8c3521fe40425dac13f202d3a060068e169d3b33540118df69e4b12f45f34e299b4646968d28f6c9b6b298c6d18db4a47f304491f504f9832413a794cb89171e3ca2689cb831a25363e6c791b49a37346c8da516f99c646966c78d389b6b346c6f0523f86de3dea8d9cb83068239aa853c5771dd930760bd8da8a3d730ac83451059dae0bc476c4dd797860a6435f8d8d1b82375c6238dad17262ee288acad115aa3d2a8b8c17b19b146d669c8bd8a1cb404484bc6df202542b68568d1c9c4b368c7128e2119c6345469e8d389c4342b471050919a36424283ed07d141a29bc53490969f8336ec6b88abf16d22d545a989b916523afa541d21115063f046a190e514ee46d45418fc11a8636ec9089171222a350c6dd9211110e03b45d49105210d44567fb8f19222623cc2e09087220a2ea28dad1b5236e444c47985c1147a2bec8f59114a1cb48448b88bcf21ca48448b88a0d14c6151c60e50e59fee3c6468c91f18c56444a882cb69157e35c49059114a3eb1e7c8fa4a83a42245c45e78ce3150645048899105150645048f89112a20b44149088bcf08ba1e5c57d8a3d1ae245cc5e18e330e023c6c0f985b71b5e350c7fc908d1ede315c64090e4a20b3fdc6bf8f6f1a8646dc51e833d09b61c5c57d8d191902315c5868d4316d2441478e8abf1a8e45ac3808a5317062d349158e51001a1b2c695904b0b860fbc7868e5f0eca429c8548aab0f8a3a1a850c00f21414396586921108ba2bec5298e6317062d349158e51001a1b2c695904b0b860fbc7868e5f0eca38648548aab020a34828f8d21122e22f3c57f8afd0fd647c43f5921122e2441478e8bcf16d2298c22e8e4f21ca2bec6a18b4d157e46cc6a3914322d61c0491f8db5234a47da8f8cff71ede47c468c83f315f6276c5a68e6d0d9636fc25b916f1ec548fe5558d66950748448b88bcf19c636ec55f8d411ae22ff472783cd150648fc7148a82a47f421c26d87970e2e3fdc6bf8d191ede350c6d78ba90b6e07cc78d8c57161a484419e8a5317861c045b48b83248e2d34736800d0d9634ac82585c307de3c3472f87651ace36dc55587c51d0d38a69089171179e338c7148b69157e36ec6b8922d1a8245c45e78aff15fa2d3488a9143247e3c92714ce290fd64844531845d23324392714cff71afe3dbc6a18ba907e634648f8cc5723e144565a69114950748448b88a0d22263c647b88ff91fee350c5358a6314da2a1c5418be918ae38a48898f1922e228347fb8a6317d2315c8f84e29a10e0ad45d48c811b762afc8898f191ff2350c6d785b703e63c6c5868d4117fa0f346ac8d7117860a643bc921122e228345b48aff248e2e0c5a68e51001a1b2c695904b1c52170c1f7895f1cd63c3472f8cdd1b0633143b28acf230a312c6db91611772158c74e8e81107a0e643b18dc11aa630444738bb49f8348445e78ce31ff235fc78c8547222536d68db921115fe2bf43cb845d236628f457d89db0fae32047368db519ee2d6c79251a594a6096469051b99b6e48163e28e8696532f0c09f8cc30732405c61d8bb89b8b155c4e78d8aa35f26e46a94ea19282153c75052518f8233be5669046a25b0bdc79e5211957e48447278b17225a33bc5b491051e3a351c9289171141a2f3c8d7916b15c629c47d98e651b8a372c5948bcf24a248448d78e65162e45c45068dc51b96441478e8b691a8e45ac4a592050812259c8dc9190965347dc6e18d4922b2359a6e2ccef16162da49288dc524222c8c8968b4b165248447279251235e2b8c8968cef1b8a359c8d2912d19de37145858b8316962d447e051a59a922a9c8828f1d16d22e0c6a3916b027e48146608b1716962d9c5b18cad21d2473c736800d0d96383c7e68d2b1f9e3f5c7ec8ced1ebe39ac8d28d16965347dc1938d0717ce058c0428b28a35f2f3c9088b171a8642e47fc920514f233bc89692511cc6267452c91af19de2c2c9028bcf24222c5c6a190b9133a2c8c92890771ac23fe46e2912d1696398c89e91bf22be304c7b78c81245e35946d08bcf24222c5c6a190b9240a44f47318e19183e04fc5538649205146be5c191af09f633bc5858bcf24222c5c6a190b914b226745338a651b8a2c8c8968b4b16d2441478e8d4724a2398c64091111c3200343658e0f19da3bec5e2897f10060c9c8548d6523ee158c553864924720854473818b1cc240ac5a0813b1f7631647be8c231fc946be7b78c071efa04ec39d87051c3246bc4ce8a59180e3df439d8471067637148968cef16962da48828f1d1a8e10244b392251d663a6c6618c27199a3a248884da19b4247da917cb67245d46be8fb8dc31aca2a9c61c91af1ba6405477e89fd03164082902d21119de2da48828f1d1a8e44b49289205236e45ac5718a711f6628f489489db16162e0c904912d13b648446778b4b1cd2) (ReplayFast.packedGroup 6 0x2e0c5b08bff063e3d845129231169e2b04647816717cd2d7e78e8deb1c9e2c945938fcb016219bc5c18b6119522f9485691231ec2160c5128b4f1b5e16dc6af923119762e6c55f8d4718e20de414c8b99172a2c8c58e8b5f1e3a37ac7278b83224636bc2db8d5f19762e6c6698abf1a8e371c6388b99172a2c8c58e8ccb1a7e39ac66691cf175242d49228d7d0256450c7d68d6696bf451c5af924f1afa311c8dd8c1f18163b948a18bc505be200c6a4524f995248c40a4924f1c5549166f58c7112962e645ca8b23163a12948b191bf19aa346466c90c31fed381e1c28c11094a31346e04d3f9a8210447f952318cde3c749188b9b1a82334c55f8d471b8e31c469f8b99172a3fcc5668e0719861d042089245228d381e6698d411b8e3fcc70380c116162d3c5938b2516463d8451280611ffe3bea703cb4f1c0e2e0c73e5245988a411c5488a212489381e5938b251f560bca922cd7d1aa53d0e6428ffa9a97304400791ba96bf31c45cc8b95123a461489c51bb988e223c8dd4b6f9caa2dbc75b52319e3a35046698dc71fe648c45cd8abf1a8e2e645ca8b5f16b62c9c5928f6117ca313c2c18529215a229c8918d4b1a8632a46d785b71c56493c8a38c951db631a42088b4f0cde2e0c7a18edea49f31c462287c119dd455e8238a9f1e692a460ce8cee96c32d845ad8b0b0fa148c65af8b5b164e2c9462788a7054a352a891cce316462c748a44c719e3a2e6c5cc8b951baa2afc6a34a3f954e0b7c8e64ee199061a24728517997023c32848c6d71d6d2c567e28d9d162a352a710cdb11c4135ce6718bbf1a7a34e272fcce11ae2171a672cff116ca34ea6c7cdb51b46363a600ccdf1a3e2f948568da322dd3cde55f9087147a46dc6a18f37150642346b88b69168a31fc9238e091ca13cde66b8f3721a635048a08b4518be2d4465981e504b23004889897f16162e0c917cbeb1df53cde8db8d431ff245045e78cb31e6e42e48469211179e2d1463f8cb3245e444c3158dc51edd48be5b38b450cf62c2c9178be719ca1b447cb8dfc9e6f2d1463f8c5f162e2a0c33d8b0917ce070c67b8df51e6e397a78ece351e3a334c6b98dc6a11f2c8c6f58b1d215d34d66f58a0c9c6b38d47198f1b1a6a423c8484a39946e28cc51c8d62a3a7337c68f902097c330f470550cd957e433288eca6714da41ee83d9074977f34546af8df8973f2e7c6bf8daf1a853aee3d88ebaa25731ec69b518b94b230346e64da7965a390a91ac499220948a66668c1d24523b4285ac2b5047642d28b1cacf22c5307627d8e9d1bee2e4460e4bfb864e2c2462b80cd0fae2f9c5fd8ec0a30737dc6238cd51d3a109c9254c4b9896492a6ffcb0b06223bea917cb0b245d3eb661a89c11552395c7fb8d1912c645947179138a0d3221c8344b43910e443a7edcb0b16962d445918d0b1fb62d0c7d6800d03863bec5988bf107f2139c7974d0b970e011c6ea881d07f212646858bf0a1bb30ac86e518994a6245438b8e8e9fd7274c7b24ef39b1a3bca8bbc7a11ba9432661b8e2f2036008c6e44cfd985a33f288fc625223d33f6422901497672ac452b8c0d07e62eca685cd0b1e052a36558845d15192ece5d98f34a12f30ac84b5227944a2f127f0caa91fc1484e68a8bdea133109c86550d1922a136c74b4baf8fd639aa7f2cca52021431e86390109e6f32345c38bea9fc330cc6068ab514ae30544b192251fc240447a289650f323d2479b89c51f623f92672c5dd19c942563578eb69abb302479a4fc396a239b40068dbf1f862f2a8d9cd2b23653f0e25b83b91e05334e6698e331e36337c68f8be51f8642b28b3cacd1e8d44d60ad8f64a3d72aa48f54ce5969631dc6728be6a3f7451c61b901b1c5e47ea8bdcaa7186622648084f4396e639f28eecaab23ba3d0c86751699a4a34f2921caab020a490a810d0ad17c945466508c3322a13f8671c8fe31fc228bc61c902099cb339470b515fa15a2f927a8cf510cb6492a602cc0914ae3012912c3091fda374c9124fe5986a2ab480a5225981230545198309096a3fb4912915f1fc93d0e6068a591e863a5c4f68f7b0f323df27a1cc0d14b2072c50c8f42a043374c8105241869a154c6e44eaf88ae24647574dd99e36360c6ac8dd91aa5475648a8e8e9c7b148452b8acd1c792a8609a830920aa2a82884ca57001e30447bd520595560414902520f8fae483a7c8c45d23b946a655588991a471174808502f98662aac44c845d2022379c8ee4fc39b4645ba602c52118092eb66d1916e97671c0452c8f3d10a23a5a690ca5304b23482681cc811be933ae2e18be6951b3bb45469010a13b2b6484e51fb804644e264bc45d20b5471635f8d70951f209c7f78e97151e294485a4de39bc63c327f7c7970e2e42d28e6cc2d2399466e0c586492055470656f8adb2381391622c9256a3c3315c8f052498f2640d26f1cde3201947364968e30a4a708ec15a90cea29711741f990ce9bd7393c6f551b9955632cc27a91b8a32703b403f90b4a2ab1ba464750699fee258c68c50f58f3e43d277eceb312aa3bf284bc3a1212e41a2900cb151db5483e586879318ae483c8194cd38cca0f346ac8df31ac22c945938be5215a334c6af85b6973f357c2db50ada15a28e468e4df3a0e2350c6d78d5f0b6d334e6718cd314d2298c6d78d611a862c8c6bf51d9954e)) (q (ReplayFast.packedGroup 6 0x56403f80ed175247227cecd41246236ec6b88b69157e491c5a88b8316162d3c57f8b6715fa0034365836b19ee38247078fcd1a563f3c7ec8f5f11ae3e7477d8cf11cd63c346288b3312fe1a445e590031dae2cdc5c8915b204538566a08dbb1ae22da455f9247161635dc730837917fa0f3456b899719ba38546f88d83210e0b046238af51d4938de5a78e5118ce2d445c18b0b1cc638648818aa705e638da918d211179e2da490c8a93246239848b98d71044604fc7198b4f1e3607cc2db8daf1a863fe47b78c3922fe2c5c85c8ab514fa258c88a8afb248e2d445858b83245e350c7fc8b4f1cc634ac7e78e6b18a2330c89f8e18a45f0034728900b18ce2cc4917517f987236bc6a18bcf19c642346bf8d412422221c57d922b169e2da488b8e091682394455f8c0b190645fc7055231a4222f3c67192311ff23dbc8448f1d179e48c47fc8f6f16d22afc6a392111cc62c5c57190b914ca299c03f8963147a2bec70c91591696342c6978e691baa207424c8bf1001a33dc6958fcf11ae39ac6288691220942268468d7f01da465451e52199c9e2f3c6718e631aca35245719219211948c67278d431ace3c746a08b69157e351c918916b027e2a9c80a818b21123c7469a8b69157e351c8b58bcf162e39947d98a7122b2372a844d089231e449488b821521422d02844cd4117fa0f346ac90891ac238cc78d81f30b6e36ba745cf1d1a6a2da455f8d4722d62f3c58b8e651f6629c474550699bd648448348bcea46337ac69a8b4f179e309c61d8c3918662bec8e78e511c12450c7328dca9a8337ac6a092311b7648445e78b23163a2c9c7278d41246231c45918b1d211a36ec5418a7b19ea200c19390d31a912c9e8a19193164e2e6c51e4c719c9e37ac9188b23163a42345418bcf18e235245ae9143100633d25aecdeb164648c458e8d411b7648445e79193147a2c9c5ae8afa964f37ac9189211179e2c8c58e906898e337ac9188d411b7648445e78c71027e2c8c58e8b2722462d6a593d143232628f47338aad17372d7457d4b5b9a8248c46dd8c71027e2d6c13990171b7e30cc5cd8afaa247393c9188b23163a42345538d66a14728848514b9b9e3a2c8c9188a8316962e6c55f8d4718e204fc73691cf1876405a5adcb2324622a0c5ad8b0b19e12d769188b2315062d745ad89db246d434e32490d299eb48c45918a8316b62c2c6788cf5178948c691885b71b5e350c8918b2714722c9468e8be4a46348c4647908ea12336648484c8f9bd6334c6a085c7191e3fc45938b2516462c749278fef147234745f2524f9a82334c2e38c8f1fe2493c638870114a6245474b4b9997063c1a927ce4f249e2aac6b34c8f991e35046698b99216e2a8c5af8b830fd639ac5ca88bca16f323c5a48b99216e2e5445e91fb1a2638aa5d7cb83175d47ee12c8c710e02294c74b4b95964e2c947e54b999e3a42dc9278d4317362afc6a38c7113822e645ca89db102647ec5d450b79bd6493c6a18c8f164e2c945918b1d17ca3d8485686cb216e2ea45a289db23c9493e5938b25224628e468e8be4991f393c6478b271a92448c51c8b251a3a2f928fdcab123f5323e78e923117362afc6a38b99172a323c6f5924f246235046698dc718e204fc5938b2516462c745f2908f1ec242b45578991060214a48918d431b5e16dc92a8deb164a2c9c5f290ad2246350c6d785b71a823d8437b9231211e2abc6698c71027e1c042e38b5d16b62c8c58e8a8f1c9e2c945938be5215a448c6a18c8919a648c48478efd1a7e2dac5fa8c71027e374c6b34a8f9c56192454790171fe230cc5d486891db149568a18c55187234fc80b8ff3198619247068e2b16f204f47614c8fa28e423c5578c8e998f311416f8385208d42ee55391cca12b295c6e68c2315212dfe6498b7f21ad34fe6f591231a862abc6a08c711382171c5918b1d199a0cd44098ba91fe242d480d4efd964a2c9c5f290ad2246350c6168c3317ea2ea45928b271ec214a47908cd31b8e2e6c69f8efc96d72c9c5928f610a523c845cd924516d6324c84a52458f6e17bc7064efd866a3adc7068c930f6e2daa927cf1d17362afc6a38b99172a493c8a38efd248a37ac9188cd318e21c046a085c716462c7461c90bb1a8636bc2db8cc722860bec32e8ff11c56423c5578a8e998f2c9c5928a391a3a2f9285dcb27164a448c51c8d1d17c949167278d49164e448c51c8b251a3a2f9277ecefd248a48c485d908ea48b393c5938b251a92448c51c8d1d17c942ee638813f155e405a77ece4f1dfa3c745cc8b95173635046698abf1a8e493c8a385c721763fc425386491c5616dc6d78d4324893bf66a49244a17748c484792451e3a393c5cc8b9517362afc6a3924f228e2c9c5928d431a9236bc2db8d5f1ab21924715858b0cba1a346be8bcd217637ac638822316462c747f7914318163bf285dca391a3a2f92847d08f164e2c947d6d06b17c94916593912314722c9468e8be4a49f393c918908f164e2c945f290ad20d6448c6a48aaf191f30ec638813f05be405a918cb27164a48c46a19123147234745f24b5f9b8e098c7f94b6198123cd2564cc4d1592216c0889046a4633c746d785b724622e6c6a08cd3157e351c2e38b99172a2c9c5928fcb016219bc5c18b6116be3fc464786e9249e451a647cb0b0cde2c945938fcb0162) (q (ReplayFast.packedGroup 6 0x35dc86b8cdd15ae33649038b831cd5481e45e8d2b1ab6167c9038e0ca1af32445c090d695c738dc918832717fa0f346ac8b6915c62afc6dd8d71247e354c0f99187210e412c16f8bb905f62ff41e68d591aa607cc2db8daf22ae350c5e7916f1cc204fc8b08ac71bf22ab485f818b1ac248445e791e114ae42e453e8f34a2af3864731504b8b6e36bc5e7916f1cc204fc56891611bf1461e6dd8bfd079a356491f8d5303e616dc6d78bcf22de398409f91871bf24586736800d1a5639848b08cc3209545866a1813f22c22a9c80b902b1842307c0c58d61070a455a91fcdbb1cc203446b88abf16d2192491f9095152206745668d61185231248768cdd148a37c47498409210d48fe6b38dbb1cc204fc5538649202e30845484d6197ae363410a4d41993e40aa571d231064e47dc71b8c9d193248445b48b6716c62b8c6a0832723ee398c5b48bc319b635847198f1b03e616dc6d7923f23d22a9c70c523f9a822da466d8d611c663c6c0f985b71b5e350c5e7923f21722f0c09f910115f638247364ae39ae22afc6a38ae31d5245ac6a18bd71b1a45347c58ca71cda00343658e0f1f9a34ac7eb8fd919da3d7c72f849f1f62466c71e82149cbf397c6608b0b170638246788efb1cd63c34846897f232e345a72fc32b14c6201a7c5d1f70c922bec619901711b204ec71c8fbb1eee1f947c58b69157e351c8b58d4324222f3c6718e5f24762da455f8d4715ca37548b58d4320e648445e7912f15da28f48ca908d2172126453e92370a8a2d044a090caa477404c5428d7f20ea2a0411d8c4b147a2d04102923a9cbf41cc27d8b69157e351c66a8dc919a230748978c911be228f28a6cb69157e351c754916b22c133866a08abf19c243848a68e5ea16b350472f4deb9bd642d28c9cdeb232542be6f590ae97ef2fdc71a4bbb9a8229bc15a8bba968335045a051439bd6450a78ecd410cca2eec8788ff0a0e741cc78e4f719a6a3dc27fbcdeb1fed393e7278d48973b35045ce4f2d9a823cb2797cd411e5d3e7e6a08f9e9ed735047b54be99a6a2fa27b1cd411ec53a8e6a08ce09b9734d46e54f179c9e3c5a6b3ce4f1acd351e6a38f1ca04735046b04bfd9a822ff2754cae30c9204fc80b8c2115212b8e6a08e4f15fe2bf45538aad15f639b43658e091ec645846b38ae29b1b2f3c5328a6b20e92f5e5e78a6714da41d2825cb831cd547a66a08d4301a204fc5e78649202e40ac6198afb1cda1b2c8f490b908123a848258b40a22b295c6e64ad198662ab480b523f9a822f0c14c86bf064e47dc5499211156a29f4540923f15a22b4c56c8add222a309c61d8c3321022bec5eb8d9d1ca62d046c687891d5148fe6a08a63242229fc5338a65178604fc5b4832723ee327464c923f027e0c9c8fb8aad23d242fa91fcafb065639b42c086cb19da48fc73190e91c3148fe5dc8e53168248fc10a9161154e062c324902aa2c3386473151e994ce29947318e19231647a271bd231064e38dc8b08cd71cc235c409f8b37204635045e7916f1cc204fc6b88bfd079a35645b48abf245a421c8c38ba91bf2350c0f98f1b1aa63a8c6a08e6101a22ff41e691f90e7a102475091171b053a8e85c86491a82299c53280d1027e2ff41e68b692316102475082151b063a8c5dc87210f4235ec729502395f645cc7198f1b03e616dc6d791009d4730ec316902d148a3a8a8c3cd4117fa0f346ac9211179e30cc556823b056a405c83a8d431b5e19248c385b6966f393c5e792111cc62da46b28d4924322afc5d4922d210e314611d82b520e9458678e8e37199a48c41939211179e2da455f8dbb1a8e486457d91f718662ab43249017027e38e48b587e51a86404c5429075047634bc51e4e379e3a48c41938b691c6e2da48e2909d1ae138de55f8dbb1a8e48648fb8649213e38dc5738e15188a2a4271bcf1d16d22afc84f8d471c6e19246228a909c6f02146d44e1582c6375284fcf1d239e351a84ed24702c6021484e4f1fa13e3c7a7cecbcf174e3dba84fd211179e01fc0769074a463393c9188e63213e35945e78d491ff23dbc8908ba91f3a36ec6b88b69157e44845d492471b5e16dc0f98f1b169e39448058c6718d6309c6418c7717722fd46dd8d7116d22afc9238b51169e35dc5858b831c2a440c66c82f317623c32890d211179e258c4439074a13f35049188dbb169e398409f8d71157e2ff41e68d5916d22e0c84f8e4f246236ec5a78e61027e35c455f8bcf16d2491c7ce8e51224230e46dd8d7116d22afc9238b5117062c2c5a78d771cc204fc728900b18ce31ac6418c77177238dc6d78bf50b6e07cc78d8e1519b22ec488182f31e1944866138c771ede38dc5fa8ff91ba6359a84fd09f18724724843922d224236bc5d485b7155a07cc80b8cc31cd60b7c32488bd1772354c6c384a71f8144866dd9211232a398409f8e63179e350c85c8a6514ce29fc70c9239042a0e145b0509f9a8234d46dd8b83169e2f3c730813f1ae22afc5fe83cd1ab248445b48f6f1ff2350c6d78ba90b6e30cc55681f3202e330c16f8649158a2b0c5dc8d53213e350469a8dbb157e2f3c7b78ff91a8636bc2db81f31e362c2c6b88bfd079a48445b48b5516a6160c45e8cff1b0e33c475f8cbd094e162c8438d83224208ec8b091ef1b95427e7358ccd23f21c843d08dcb1502427a8e4cbcf2422) (ReplayFast.packedGroup 6 0x3b166a991f703e62afc16f90870b6e2ee49198daf1a4a31f46a18d0523e237e417d8b4d230d36066b28e4f24322afc6d78b371a0a47c484385b71b7a07cc640920b1aa61f5c8f6cb5516a62d344dc91ed1ca1417e71b8aff1a122a9c557906b1e32359c7fc4f479c6e2a0c58b921115fe34245298a7f22eb2fa48354a359cc204fc67e8cc31ae22ed471b8a8317fa0f346ac8b6915fe342451a8d43157e36bc5fa82df0b6e2ee40f98c7d228a354c8ba8e610e0237ec6b35175a0d6359c91c818b1ee242fc3fd865d17522d348ba8e6c946b28d45498e61088a1c0471b8a83162e48445e78ff921723c6455a8a8122263a1c6fd88b115862b1c7a384df20be198c6c05175943a2fb46ad91751da92ed671b8bb51a863b1490c914122262abc9108ec5243238dc8a0911315062c5c5e78bb51a8642e43248ab517ae2abc12c8a531526466c46c813b1c723eec02c83c71d0e37ec52190551d260ae471d519b9cc6466c70c52219c7a35825dacec5243238dc8a09113155e09645298cad15062da455f8bb51f6629c46a38c1f22d6192488a8701027e40ac10a8a411d0d3b167628e371b76398491091f11c9e192471b91f11c9e04fc5418b1715fe34246b38fcf1c6e47c46b38c991c9e04fc3808a83162e2f3c52982591bf6458480b8c391b953f3e8358be91ee248e48b04ec59b76398409f87011c6e2a0c58b92111cc62f3c6a18d651ff242e43248f1914fe45848898259155e3a1c520902aa3e32a0c58b9211179e3fe485c8f1923e23dba910cdbb1cc21c0471b8a83162e48447318bcf193248843248e4f1d8a3c5a910ce37150648845d48b4d190236ec730813f1ae22da455f8d47195a2d9c84e8e6d001a287467b8d2b1f9e3f4c7eb8e4117da235c716900f22da2e0c71b8a8316ce2d8c3f58e6b1b9e35028b6d087166e393c6b391cd17ea1fec2ee916c993338dc7318c991ff23c648898aab155e3c5a64cce4f154e359a910cdbb1cc204fc71b8d051c9e19245684d0595062c5c9088bcf1ff242e478c83f322253b167fc90b91e3229fc88982591bf6462c6b05161a42229f488a8bbc9a8344145978e429b6712dc6408b6911b61f5c6d98d40977b299453382149f9348445e790b914fa29fc6dd8e61027e2a9c815818b1ac20e1479a4c639c822fb46314b3795062c5c9088bcf1ff242e478c8b3698c71fec631507d95062c5c9088bcf1b963dc459bc71722252bd65b48d71157e35dc730837918762bd46228ee49a8348d47974c639daa318c6a08d689d9725046c14e378cde2f3c71b8ecb166e486483e8b4f1d962cdc90c8aad186638dc5b48b5716a63f245de8aad22c22ab46198b6916aa2d4c55f8d4722d604fc5e280131b0e39fc6619016a2c3350c8b08b0b169e2da45aa8b531d8a2f9c51e8abf002635c46c38b291cfd2ef68fb8bb51a8645845de8bc51a0a1b4486d8969193248827e4cb0b169e3b2c59b9219155a30cc71b8b6716c62f9c0098fc923ce2d3c5f380131b0e289467f8b5516a647fc6748e7f0cba23146618b41155a30cc5b491ef1a862afc6a3916b027e40a28f7cb6922c2423451e8abf23de39846b88cdd1772008c8b151e7a3ee479c8fb8aad186648445e791611bd6350c898813f0c92405a8f3cbbd176a350c84691e71932345c724507da242350c83e8b69157e351c8b5813f18662ab45da8b5516a6399c6618e7f086233cc5e2507da0fa408c7198f1b03e616dc7ce5121979e3fe48908f6e976b47dc5b48abf1a8e19245da916a977b28f4730813f0c92405a762cec50fae2ef46d384309ad73fdc68c4b379b7635c47308abf1c6e2da459b922d228a421c5dc8b0b178a289467f8cf1174235aa59bcecb166e38dc6dd8e61027e39246618ad09c932d3c5c18e48966f36ec6b88ecb194e38dc5e78e4f166e48c47fc9121210e3dbc64c9221969e38dc5b38b6316162e0c5e291ff0026070c7e48d51244132665a78c9905f632245e291951c1e42342cf8e5d16664412765ce371cc63b2c71b8bcf16d247a471b8c66a3d32bec6de8abf1b7635c46d7916f1bf207cc8f4923f1cc62e7470c523f97722d3c5fe83cd1ab22e0c5e281c31aa239ac1cc923f1aa53b2e6b28c67175147a66dd8d711cc22afc5b4922d210e45145dc918519ba2c2c5e28ba1144a33fc89b51459aee1e843909144973b2a9c6dd8e61027e30ec16f9028998f2b346634c6796a22d3c5b48b0b17062f145f581c318ce33dc7288df502c62e726d3cd4d1b4d38de5a78e3695c72b446b252319cc635947279161175138de71b9231064e2ff41e68d591cc62da45718d651c9e486455f8ff91b7639846b88daf01a216dc0f98f1b1aa638cc8f48ecb1b763984068862d0f8239c2765cbb9191245845d48e6d0d9628741b58ced1ab63b2c7298d83081225048508ea11d3e358466184cf1fea013c7068eb7113a37c28f4cbfd079a356491883271cc62b8c6b28abf243236ec6d785b703e6354c6b88e6116d247a45719219210e48c455f8e3719120bec8258dbb1ae2330c8c3504b97fa0f347318d65243236ec6d785b703e63c6c9188e371c9e421c8258d83214639828f4cbb90f8231145484df199223e7a750c4091d4145869088c51179d455e6b68bf8a0970bec6448c591ca612246768d4d0dee3b5476b8ed1165e03a484651bd991246f4729518796d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x344a7d9cbcf17ae350c8c78dbb157e35c45b48fb317721f046a38aef22d5441e5eb8d4316d22afc6a3916b0f822bbe6228a90947b2f5c6a18abf179e463c6dd8d7116d228f49169086947b2f5c6a18abf179e463c6dd8d7116d2351c84e8ccd17ae350c55f8bcf231e36ec6b88b691f662ee465d8a6d1fee2a0c6d785b703e6351c8b5837917fa0f346ac8dbd239230dc7b78a3d1aa61f046228ee4947b38dc6428b47087a37127d9ca67179e29b47fb8d1917ae350c8c78fb31ede28f457791072392421a51eca8317ae350c5e7918f14da3fdc7d98f6f1c6e321c5338d19168e28f45e78a8314ce29b47fb91951a3128f684391c91c12394266bce37190e2d1c33d8893097a362a7d9ca831c6e200c71b8c8715062d1c0ec8ffb1a02004c5e2518f94da299c8c78fb31ad538de71b8a8319ae36ec51e8d431f662ed466b8dbb16d22afc6a38d81147a350c8118e3716ce427c4098afb20be2fda5daccd71b762da455f8d471b0228f46a19023176a47dc8b9865d1c6e2a0c51e8d4319ae36ec90c8e8b1acd45ce8b98cd71b76486471b914122262abc6d99015184e38dc5418a3d1a8645cc66b8dbb243245048898aaf1e8e33f45fa8db3217e2bec2ee8e6719862ed48fb8b5516a640140068d79027a3afa811d0831b5e408c8c64db3947a350c7a38cd71b7648640c58d669ccf28f46a18b6919ae2afc6a3916b1b76399c8518b40947b2ed466b8dbb23ee38dc5418b371a0a47c451e8afb13b62d347368dbf1b653d1e6c08cd71b7638dc8a09113176a47dc5b48abf1a8e3d1c5418b1724222f3c57f8e6514e245ac78a844521422d047338cc315862b1c6ae8dcb118a464455b8abd2106137c8de833d238228f2733ccd71b7638dc5418e6522e6360490c914122262abc5da91f7157e2c5c5e78b6915a2405c7338afb185a372c84f8b4d17ea231473685dd18c628726c0ccd71c6e2da455f8d471b0204fc8b58d4315062c5c5e790b9156a2f5c71c8059027623646dd921905be45048898aaf15263d1c5668c451d220e146b08e3b20aa28646fd517399ae36ec71b8b69157e351c09f916b1a862a0c8f88d0515f632045da91f7166e28f43eb91111a5e26e46df91da9b03335c6dd921905be30ec71b914122262abc80b4cd7976a38dc5418e631a7a335c7308d71027e36048b98c991c6e3b14843905f15062cdc6a18ba91b022afc7278b4d248e45d483e8e6d143a2ff41e68d59176a36bc2db81f31aa647346b35173a28248648fb91732322444c7198d43155e3c6c68291f103e62bec2db9017187630b46928abf0bba32045b48bb9249a19746318a1d200945d65418b1724222bfc8ba8d08a39b2afc730813f1ae22da48e68bf50bba318c65d865d15ea2ee2923cd7116d2491a762cabf1ae22da49168ec51c6e398c8868ec51b0239845fe83cd1f9236bc2db81f31e362ca41e090a31b052ca65948ec51c6e480a886cd651c9e34148f88ba91c6e2a0c5a68e6d1b7e36ca901ca8316d2236c901910d08b2167c91a8f2c96532afc7e48ec50fae2da46b88d771b02398409f8e371506236c8ed8dbf16521f5c46d91db1b7e2b445d48c811bd92ca666c8ad719ba2ca45518aad2419318e63d8c629f93360471b8a83162e398c6a18fc91c312ca646d8b6916aa2d4c22c8ed10b3e35e45948ebea3b72da425b8ed71da2126422c8f2e9d8b36045da8e3715062c5c5fe83cd1ab2398c6a981f30b6e36bc6a18d651f9238626c0cd711cc22ed471b8bfd079a35647318b69198636047628d811cc23d1c5e78e3715062c5c90891db1e3607cc2db8daf1a8642e46b08a7d158e3cd2762cd5323ee36440f98abf0b6e36bc6a18d651d8a2cdc8f88d6105be421c8508bb905f628d28edccd71c6e2da47199023157e476c7628daf2236421c59b905f1c9e36f416f909ea3b7335c7199023157e36046618d711cc238dc5fe83cd1cc62da48ed910b19ae38cc8118abf198635c471b8b6916aa2d4c6f88cd71c66408c55f8cc31ae238dc5b48b5516a632047cf8c8119861f5c8f64f9fa10e2cdc72782df177219745a68e51001a35e409e8ebe9be336f46828e4f05be2ee4644865d20be421c4dc8ebf230e02fc3ee8b3f1aa23f7c7858e0d1d6e2eac6f8510b9b5e350c6b28b371ac20b7c8438bb921421f5c51a51db957e330c6b88e3715062c5c9088b6915fe34248f88e4f05be2ee48ed8a8316d22d545a989b9094e3afc88587dd0b3e1a9c36b8ed71c1a15ec24c8f9f1b2a324463e8eb6a3b7421c8ba907ca2372afc6b88b6924593b1655f8d711c6e2da46a18b37245a421a51ad1bd1b0545d603f88f322e9417e5418b1724222bfc68484db047645d26c0ccc31ae22ed471b8bfd079a35647318b691b02330c730813f1ae23d1c5da8bcf1c6e45bc5fe83cd1ab2398c69e921116d2417c51a8cfd19663b1482f8f47146a32cc730813f19fa330c6b88bb517fa0f346ac8b6916aa2d4c78c911b1ff22afc16f85b71a862ee40f98bf5228a354c63e8d672472062c7b890bf0cba36f475f8b4d23b610c2762d113067a04147628cc31ae247145e78a8322de398c69e8b6916aa2d4c9108d7119ae2ff41e68b691c6636dc8118abf05be421c5dc9233094e3f0408e8d790b3e4412910cf1b03e616dc6d78d251a8634148f88df918f62d3484e8e51001a35e475f87cd1cfd) (ReplayFast.packedGroup 6 0x348f28df502c63cba889ce3723a2350c6828bbd15f62d147fc8f19222648445418b17179e42e453f91f1166e398c70c8b671f8637145fb8f3723ee3984380918b1bf635825ded1d11a863fe478c911324222a0c58b8bcf217229fc68291f1166e398c70c916f1c6e2ff41e68d591b76421c73087eb1f861c045a48dc51bf207cc6a982591bf6462c5de51d19c6e317c5fe83cd1ab22da455f8d4716922e0c8b591d1236e417c5d48b51228236ec6b88daf213a16dc8f281f3001a34ac5e58d1302b6354c7358cc303b22bbc5dc5141a3a246dc59b8d6716d22afc6a3916b0e0245048898d8d0682291a6c6d1412226294c8e891b724220cf455f8a83162e363482f8ba9166e359c8ba8b691a8e45ac1bc87011c6e2d245258aff1b8a47dc5238dfb1e2a42846e68b411846304c60f925b199a473c31687c11dc9496e5c18e3716922da48f2800d0d9634ac6768f0d24b61d947b551b796ce46da8e8cb831c6e2d245418c5f16ce1fac8e887eb16d22afc6a3916b0e022e0c71b8b4915062d545ac8c851d922d4c7e18ba91a0a453c6b38d711b7645048fb90232226291c8c8811d230e0c8c19b8d191ada3b328e8d1d117522d444ed91e5001a33dc6958fd91796235c78683b91e062e9408e9002a3a3484457f91d11a113f0e71b8c850fd62e0c5a48a8318be2d9c4ed91e51f86003424c811d166a3f648018de296a738dc6428b6903b2204c17d8e6b21ae160c9038f6aa32336ec5b48abf1a8e461c8c88dbb0fd62da455f8d4722d62ff45a98daf0b6e07cc78d8e331fea455c00e82991cdd455e5a08545040a2c5410c8adf15b63b5c768849908b244e28c3d1c12321453e71b8c851d922afc5b4914f245a461c70883230af60cdc8ab8d18a30f2da49168e37190a461a68cc57b066e3b5a8e8d1d107e6258c7b8906aa3a32a0c58b9211179e2fa46e585c1222538465fe83cd1ab22afc6dd8daf0b6e07cc6a98d7116d22ee43e08c371e3638cc6a3916b06f23fd400e8e1123a22f52708cb69157e351c8b5837917fa0f346ac8dbb1ae236bc6bb8bb90b6e33640f9817b1e36354c71987c11c21474601191d0a36f2fdc84391b6a30f076417d91869fb70c4471b8c5f16d245ac7ed8b579a862d5a82cca9520b136365e78a6514d6363468c8ff714e2350a5abd12115f53a065e58b311d0141f690d8d82a2eb45d483e5193a4222f3c8c991429e3f3c7c5e75199979e48448e48f6f1b963fe411d91989f6730dc8094bd7939e3d0a523ca53240a42a2525cb691496291c5338bd71a862afc6a3916b1f662c5c5f48b572226463c61f8ab122cd463e5eb8d43175238dc5fe83cd17ae350c55f8bcf231e36ec6d785b703e6441c5338fb3162e2fa45ab91131ae22da46a3916b0e0229245238d59170642747b98d531ace09645558e86a2cf305c8b34dc59c6e32146e2510797ae350c5e7918f220e2f5c6a18abf179e463c6dd8b831c6e2d245b48d711a8e2d5c82f8ba9213a47940068b5118be056c5e551078fd6421a5abc66f1c6e2d1c5eb8d43157e2f3c8c78dbb1b5e16dc0f98b691ae235dc6a3916b17fa0f346ac8b57220e354c33d8cd71772472c66c8bd5188639a45eb8d43157e2f3c8c78dbb16d235c46bb91cb19b22f545fe83cd1ab236bc2db81f3220e354c66b8bb91c6e008c6e18ba89cd339a465d8fb3162e2f5c6a18abf179e36bc2db81f31e3638cc5b48d4722d60de45338e3717fa0f343eb83c109d2372c6c18ff5187a2cac7528cc30ea2362c63c8bf49cd3461484351cb97fa0f345eb8d43157e2f3c8c78dbb1b5e16dc0f98d7116d235648838d531c6e19ec5a38c5f15ae33748e58e371cd2155c6c551cb9a1a421a734cfb3162e2f3c5338e3718fe32148e48dcaa20f2f5c6a18abf179e463c6dd8daf1c6e2d1c7d98b1716d235c46bb8d4722d627045338c5f16ce2c2c5c19107170638dc5a38bd71a862afc5e7918f1b7636bc6b88b691a8e45ac3f78a49149648446668e6916d22f5c6a18abf1a8e45ac3e08aee9cd32ee464381d91cd60bcc6988dbf1bca479464f8dbd1ace2aa434e8394a20f441c5dc8c8703b245147248e6b10060bcc6e58fa11a6233cc6df8fa71bca3bec8f28b31165a36f46b391031bfa30d46688c611946041c66c4b579c6e2d1c7d98b1717ae350c55f8bcf1b5e16dc0f98f1b1c662da46a3916b01a2299c5fe83cd1ab22d545ab8e691b9632144018b0b23962f9c6a986d1002633e45f68d011d82390c7a18c5906462cbc5968cc31b063fd477f81771b6e08bc4a081e51d2939a671b8b47179e2f5c6a1918f1b7635c45b48abf1a8e292c62f8e6916a242748f2800d20c644a2734cbd71a862f3c8c791c9210e2f5c6a18abf179e463c6dd8d7116d248b46d785b703e63ecc71b8b471e36351c8b58445149a291c5fe83cd1ab22c2c73491db239633746798d53159e37fc4bf8b331b6e48dc0f28cbd0a8a3b2c26f5129961644a27d9cbcf17ae350c8c78a6d14ce2a0c7fb8d191f6628f490e8bcf17ae350c8c78dbb14ce29b47fb8d191c6e2a0c5a38d7116d22afc6a3909d1c12479290ed21d1ede4724845d195210d48765848e37168e3214401921d211528f63378a82a39738dc5a391ca9f672a0c71b8bfd079a35645eb8d43179e36bc2db81f31f66354c33d8a3d14ce29b47fb8d1916122d1c79281c31aa2)) (q (ReplayFast.packedGroup 6 0x36bc6a18ff91c721f9453c8e5721623dbc7984a559e76303452a8f831e8a41144968b831f0d3d5e6248acb146628c46198aad1c721f9409f90731fda404c7ab88990bfe3cea7c3caff027e2f0c83990b5079a356446c8f870d3a32d48d28f6f1b463c6c6a984a71372481c7358f0b169e33143b2834b23e638825e7cbcf1a8d35c65c88b931b52351a83cccd318662ab471c87e5027e41cc5e184fb11b22b5c56e8c6d1c5e04046688e3d20f232d492083cd179e351c66a8df721b63fc46b88cd3027e13ec71c87e518da2b745e18ad7179e351c46c90731866334466a924121b63fc4914c7eb09f62e4c22c8d4717de48a25e7cb651fe535c657f813f1ab204ec8d28da31e36354c25389b92452220c8848d82996b28cc5188e390fca04fc8398fed1c0a258c79d4cafa40a388271ecaad1c79306603f913c95b72b6c8c28bc321692b7e670913995b62b7c89c50cd9702058c5a68e6a99ff00346418b4d1ca13d767ae8cff160e1f426e3cdc716ca433455f8bb9210642d2830c759181e3702539cf171aca31b45d44bb78682030478552019c1a3adc23e8c69240135ae5348a6f1ad542666e98d24a38f29bc8e34ad995b22b6c84c5225954e30e491251e199824782868cab114a64342928cc45033a494284bcaa9212d377e6428b471bbd3c565db8f1497a329cc5e84ad595aa418282ecc1920b940e660c9038a09b2a54826506594be4192829cad520a5411656a9044a0af297c82b504f9626413a86ccb1321b12c1e5838cae95a72aec5698cb49fe7371c6b88ff2a1b735c42e34cfb998233ea903c2c3240d435e39090d696ff140c5bf519d969a4672724c66f1c9143fe0f090fe9e4b2c2c7924f1f96963942896cc0f225948165299204a487294c9214d139692344a852cacf2149454e1f99152a1bb2aa486e4c4b884e312a84ac6492129427684e86bea3cb2d148f24a5d94b2297292cc72124b141be78f906ea17f2ab485f4f1f9e3e28e26b1cdb11ac53cc66d88f30a3572e0c57f865d172e46dc5d58ac11bdd2eae3d081ff034a3c2c5d58e0ca36f1e844d285651e1634b470651998c922a4258bcf19162e2fa25b4d2071e11380e38b8f3ca29345246714d6996222c4c6b450e19d46171c8708cdd1ae141e627d90731b25319e5b391b51b5e35925b3ca631b5e35946f04e37879a360a6e3cdc719a72bfc66951d18aae2f5a8f8ca1d1ab63ada636cc3702f633426e5cdcb1edd3c7e7b78a6514d6372e6e58b17962e3fda57fcaff1e3e31b463291f123a22c2c71b8b6718ce200c5e290791c05319e78f8c8d191631946338b8323e247445858e37168e2da45b39199236e46ac6338f1f191646648db8c8d170647c48e88b0b1c6e2d1c5b4867b21b6474471b867b18ce3c7c6459199236e32345e7916f170647c45a38bfd079a35645b4897f165a2cc45998c6119e232f42a28afb1ed625a476b859f043234ac6ba8e6b17f22ce45d48df92422350c0f98ff91e36354c7b7879f1b052bee6338f1f191646648db8b3323a225fc5968b3118c233c42a28b8323e238dc5a38b6916ce18cc37b854b0b062fe476b8969200639f459c8afb157e36ec9168d70a1b737fc3688a25038633cc86d8cff1aa225a489b8e6b23b632f42a28cc3197648448908d43157e384c6a390a322d546ae5e291ab1c061b445128013038633cc7cb90db19fe3f1c6a88dfd12d2126472491371e1a476c0ec854517563c3c2b98b5495ff3c7c64591d11c6e2bfc57e908d1ec6200c9134cf1a3e247445858cf123023b3a630cc671e3e322c8cc91b7191a47445858b6918c225a44be8f2d1f9a33c2630ccbb23a238dc33d8c671e3e322c8cc91b718c232346328b4716d22d9c91b8cbd0a8a3f641798583117a3e846988fa71ed63f1c90891211a862afc6a3916b1c26428c6618de51bfa328c083809d1e1d3f666338f1f191646648db91d1246e32345c191f11c6e2d1c5b48b671e1a39ac6618fd918ce3c7c6459199236e151465e8cbb23a238dc33d8bfd079a35645b492112242350c55f8d4722d603446d785b703e6485478d4fd99e5a3f648014e1397fa0f346c18e12a4233c7c6458bcf22de319c5fe83cd1ab248445d48afb1bf2350c55f8dbb03e642e47308bd51e36354c53e829920f92ce671b81d91986474433d8c671e3e322c8cc91b716722f3c5b491211a862afc7088d471cca42a48fb8b411fb6372c0f280d123e92d565aa8b590e4a1b147754f1f98ce2e0c8f891d1161638dc5a38c5f16d22d545ac8f1f162e34345c191d1161638dc5a38c5f10062fac5e24d0da33246dc686910317d63cbc13987250d8a0bcc5f38efb12d2126489b867b165a3c3473591db0a8a2eac0ec8eeb9dd63c3a8dbd1b7210e2d5a78fcb8323a22c2c71b8b4718be42344018beb1789423663391d124222f3c8468f1f2242350c8ca91b723920ad47fb8f6e9e3f319c8e88ba915f6350c78f908aa11b2f3c633908d2286350c8348ba898cf474471b8b4715fe2bf46338e3723a22d1c704922b23c9319e6338803232638dc63f8b51170647c48e88b0b168e317c7408b51170647445858e37168e317c5f54e819d023bea8c9d08d2326350c8db89db23ca3d8c3654c6798ce474290dc427243547c633791d19c6e317c5b491d11a8647c46828c85177a2bec5a88b452226056c47a91031796) (ReplayFast.packedGroup 6 0x296c5548f3b027e2f0c55f907311b237245e78da921b638e47f6913319a604fc5e18abf1f762f3c6d490db04763fc41618ff30aca10444d28f5519a62bfc09f8bc3157e2f3c6d48fbb21b608ec7f882c314ee3cec83990b5079a35646af85b71b5e350c2c188bd1ab6383417d90f921613d565c190c8a26728e47ac8ff1225e44cc6108c1f1eaa2a7c7a24a39978610447f94f5995fe29dc09f8bc320e642d41e68d591abe16dc6d78b83153a3fca8b4d1691a712a7657f82c31a8615944d290c90b0622f46ad8e0d05f643e485850c98fd63c2a7ddca5b155204fc5e18abf20e623646e48bcf1c721f9427d8fbb027630fc60e8df721ba30dc62190c920ae404c542907714fa2a047c18a9d1eb141de57f813f178641cc85a83cd1ab2357c2db8daf1a8638f446c90791f252c566c38b15091e3afa52dcaff027e2f0c83990b5079a35646af85b71b5e296c6718e191a71296e57f813f178641cc85a83cd1ab2357c2db8daf1c322a5e8108f31216528c66448c8720933db46b28d389e7704fc55f907311b2372479d8c49027e2afc83988d91b9238e48248c070bfe29647a2504999a62bfc09f8bc31c721f9461a8abf179e41cc46c8dc91b52436c71e90b5079a04ec61f90491fe228c4808901d152e307452d8f9320ee302c6008f1b1b061ba479950778276296c7f685eb1f0641dc8224f3b95fe04fc71e8bc320e642d41e68d591fda221c4b18f3b20f628e252dca5b14be3e0a83cca6b20f128c661f813b186a28c457b813f1c7a41cc7d888d9182e3e0c52d8f93151228ec669813f1786436c55f907311b237248248ff1179e36a47f685eb189630747c78cbb221d3e3e09f8bc30fd62e0c8bd8ff298972bfc669813f17862afc53c8c011e3623645e790db20e637248248ff11b52314485a83cd1fda17ac7dd8c4b1b06389c57f8cbb17862afc6008f1b20e642d41e68d591abe16dc5e784fb1a5e1fac2a28f331bee0fdc0e98d531cb207e4782859f1a56438c6898c669477179c51d4a31827e38f48398fed11b2297c82281e11f252bde60a8c091f054126567813f17862afc5e78fbb225e196c7ac4f338fd62e0c5e18ff322f710448db4c5195fe334c09f8bc321b638f483990b5079a356455f8bcf1fda17ac71c87e511b22ab46198d5f0b6e36bc6a18ff318a228e48e98f31204245ec7f88f33218a406c8088da91b9230745658c49082241248588af719a62bfc5188c511ac63cc409f8bc3157e41cc85a83cd1ab2357c2db8daf1a8640848e990db22f63fc45e78e390fca3ccc8628da918662ab480d8c1d11b237245658c491fe6104482490b1202228e47f685eb1f1e298c6039053185e409257bcf931512389c5c187eb197646da824c13f178641cc85a83cd1ab23eec65a8d530c9206748244f3395fe334c09f8bc321b645ec7f88c5120423cc47f98abf20e642d41e68d591abe16dc6d78d43179e38e43f284fb229638847998a7f12c642c457b8cd315fe3144798813f17862afc83990b5079a35646af85b71b5e350c8108f3312c642c4540914b1c42436c8bd8ff11fe62f3c27d8fed172233545658c491eaa333460e82fb169e1dcc2088b6895ef36a46ea8af718da37dc64482fb169e1dcc20890d695ef2ab4549813f1c7a38e409d8c3f20862b3471d4f3399a62bfc628813f1c7a2f0c8108abf20e642d41e68d591abe16dc6d78d431e62452c71090db22f63fc451c8ff31ff230cc5568bcf1c721f9446c8f93150a221c809906f199a307464482fb169e1dcc20890d71baa2da64d28b68a2f72bfc62890211e6204fc5e18abf20e642d41e68d591abe16dc6d78d4318662ab45e792532265314657f8cd3027e2f0c55f9073216a0f346ac8d5f0b6e36bc6a18c33155a436c5e78c5115fe338c09f8bc3157e3fcc83990b5079a35646af85b71b5e350c7fc8c33155a2f3c7f688dd1c721f9427d917b14c635fc87c85291e662b9c7178dd512c63dbc5b78c1d1bee404c62282df15ee3af2799caff027e2f0c6718abf20e642d41e68d591abe16dc6d78d4322f6298c6bf90f90dee3fe45e78fed11b236a46e48499159631247998a8112c63d547b78ccd206e3072799c13f17863fcc6198aad157e2f3c71c87e5203640446668c1d194a26942b28f3298a33fc4628913296df090c6488c8905f62dba81bc2fb220945ee57f813f1786338c69c9073216a0f346ac8e390fca3fe485c90751abe16dc6d7917b15fe2c6c58c8bff17ca29ac78c888708ba41bc71f8c5716121e4c81b517ba2f6386271ecaff178641cc85a83cd1ab244746d8502196422c7c810505398662a4c71c87e5027630fc4b18c0723d6414c7c15079a0ea28e2518cabf1462334c57f9079027e2f0c71c805920e613ec6b88bcf1b5238f485a90db079a35647c38ff114aa34bc7ab8e9d05f63fcc4d285650822383465a86d71aa634ac5d68caf236e2cfc7844f57827e2f0c5e790791ae213ec7ab8cd4946328c45568a931c7230fc8218a57159a3d22657cd910dfa1dcc6578db6996b26e48d54f87946628c46198aad027e41cc7f69133056a08ec79d4a5595fe04fc5e1907320f22f3c6d490b5079a35646af85b71b5e350c7fc8d7109f6335471e8a33146230cc5568a931fda38e409d8c3f1a5e31247f98f5715da3a742088a5515fe04fc5e19073216a0f346ac8d5f0b6e))) (q (q (ReplayFast.packedGroup 6 0x2e045a68f0f20420f3472886cb16aa360c78d91d296ab2f1c44190509e1f40841e68d591abe16dc6d78d43190241ba57fd021079a35646af85b7190231dc8b44ef1988a067474851db956a305c55f8657188a3a4477291db1442301c7784ce5988a0e147484f939c7a41cc076807f1f25334e6728cd2a23b2bfc88e4d8f95fe363a600caff180135ce57f8d72977f2bfc5df4b9f95fe2e7a5d6caff175937ce57f8df29b6b2bfc6da4e2595fe3892714caff1c5143e657f90f8a1d72bfc87550e395fe438a7d5caff1f553f2e57f8fca97ff2bfc5ff4ff19fe2334a6afcaff1abd3cae57f8f2a9ed32bfc7b44fdd95fe3f72790caff1e41313e57f8c4e9c572bfc7154f6195fe3d826d1caff1b45386e57f8e1a9bfb34f47a48bee9eb33d645fe4fc7970e4142827d04f1ecd3e5e3248dbaa2d72f0c3a08ff29c27223c752513795fe40841e68d591abe16dc6d78d65226e36ea890c6d71dbd45a68b48f6ca3b73e0c75e899720ad45de5e18abf22ee2f3a89bcaff20420f346ac8d5f0b6e36bc69e8d651a2a19246a98da2a18f334c81083cd1786436c17d812b1fe2360c11d82f7218d36ee6288c33202d484612192569673435c6ea4bf99a7a35d67a490b295f7020c48e8c451dc933c661c8aa7202d31865e189231fe52cb65878b131ecd3ee657f8d47155240841e68d591abe16dc6d78d431f723ef4747913b14a237225fecaff20420f346ac8d5f0b6e36bc6a18ff921623dbc7a44a3b95fe28ea5f7cd392166338c7984d4795fe40841e68d591abe16dc6d78d4308ba47ce1f98dc8995f2bfc5449021079a35646af85b71b5e350c710911924822c6c7d54f5784c63fca52acaa918a242f27c3c5651ba92da62bb8f14a04b2bfc81083cd1ab2357c2db8daf1a863fe478c8e2122324904829cb2120d62f927c7c2b52275312e57f8cdf1a3e2eb48af4a3b96362c647d54a8995fe2c8458f8faaa2ef1c848bb4e1597862afc5e780851c292bde38b8797180542ae6288ad0a0432f0c83990b497db20748054fb19aca34e46718fb11e6246d2599c7d7064e03345a58d071cda2ccc58086cb143a3d8c5f68b111c8541be7fc8f6f1eda41bc81090aa94bf2f747accf6f1e613be65328a6b1b91488e57f82b11da2438c2cf4b33969641ec76b8b33166a488c77c507b8dee2bfc87c509ba136334a52dcaff1abd44668a48e2099b71afc69d8ea319b62e4c5cb8adea4832c7c58c8d459a8a45228e9caff1b4645bc8e94add95ba2b9c7ddcbc31baa2f3a8bccaff0fd62e0c5c988fd08b240ec6958fdd1cd62db48bc4ae398a2200c571507799c6386469c4fb19aca2d9c69c8b21163e338c8af4d6995fe1b641bb8f651bba2c146b48f609b9341d47988bd91afe3d265908b1f22bd433e83a90211e62433a821d0431e91314657f813f1786314483990b5079a35646af85b71b5e38645f14c5199a62bfc09f8bc318a213ec55f8bcf1b9238e43f28c6d1bee41cc85a83cd1ab2357c2db8daf1f6241dc72b8a311f7628e486d88d924823fc46668ae71baa324488c8cd3027e2f0c55f8bcf1b922b9c6ea8fbb1702436c46c907324823fc466684fb1c721f946368df7192214a422c9050a2333adc17d8dee9f63334c57f813f09f62f0c55f8bcf1b9238e43f28c6d1bee3eec51c8ae71baa2e0486d88d920e649047f88ccd192204045548b9318a23ec488c8aff19a604fc27d8bc3157e2f3c6e48e390fca31b46fb8fbb1472436c46c907324823fc46668ae71baa324485a83cd1ab2357c2db8daf1a863fe4628896307e628c48488b21163e296c7b790ad17c944667179119184e307c83d8a511e8232f492b903b0b0614a48648eb916e62b047ee507b95fe04fc51c8bc320e642d41e68d591abe16dc6d78d4321222c8458f8a5b2267350c7fc8f6f215a2f927ddc13f09f62f0c55f8bcf1b9238e43f28c6d1bee04045548cd12032309c61a8fbb19a62aa46e481011c721f9480c8cd1186a309c09f8bc3157e2f3c5738dd509f631b46fb90db14c60ad47f88459224d3eee51c8aff19a604fc5e18abf179e37245738dd521b641dc11d8ff104860fcc6489073216a0f346ac8d5f0b6e36bc6a18ff918a242445908b1f14b63dbc8568be494b72bfc58f8b2105f63adc62786d6a12329dc5b391492162388417d90911bbd3cee57f90e2a24f2bfc1218c91178641cc85a83cd1ab2357c2db8daf147237bc92c82fb224d372657f8cd3027e2f0c55f9073216a0f346ac8d5f0b6e36bc62890db179e38e43f288d91b52372479d8a5b1f7644cc57690dd0f4228e483d8cd3027e28e45e190db016e3d647f8507ba0ee44ec15a845d1bde3fc417d8b7f1c423d1479891b49e8b36bc69e8d651a4a377c0838d990dae38325bfcaff1b5e350c67190b91a7234f469281071c1a438c36b513395fe334c899907714f204fc5e18abf20e642d41e68d591abe16dc6d78c511e763eec5188bcf1b52436c51c8b7f056a3fc45d58dee96ff2bfc09f8bc320e644cc83b8f3b216a0f346ac8d5f0b6e36bc6a18ff920de2bfc669813f1786436c46c8abf20e638e43f28a5b227649047f88fbb14722f3c6d48a7918a23cec85a83cd1ab2357c2db8daf14622eaa6f7cd431ff23dbc7988bdc97572bfc17d87a1172e2e0c3f5917b23c22eac6338def16922dfa7aacd431ff241ba899ccd31f76) (ReplayFast.packedGroup 6 0x2f3c53c912720420f346ac8d5f0b6e2eaa893cdd519222e0475b8e450a512dfe8529021079a35646af85b71b5e350c7fc8a5e9a8f0bec6a38a7917862afc81083cd1ab2357c2db8daf1a862f3c8468e2122322dfc6ea82b1224d423617d8bc3157e2f3c5a78773211a2ce26a3d021079a35646af85b71b5e350c6e44f5197862afc81083cd1ab2357c2db8daf1a86429483c84b515522f3c71e9073225e3e3c80d901914ea30840808f509b0b429425a8bc3157e40841e68d591abe16dc6d78d4321b62f3c6c290a51a8e2f0c2c084b51552330402288991f663fcc5e18abf179e431c5ed8b811ba936167f8912f1f1e37227d9cbc3157e2f3c27d8df7183a3eca79fcb8318a2374c5e184b5212e2afc5e790dd183a47ac85285811e7e3fcc6a38bdaa18f2f0c81083cd1ab2357c2db8daf21b63fc46a180451bde29e47c3908d0dae3cec88c4bdb978640841e68d591abe16dc6d790db1fe2350c0228def14f23e1c36b8d991a56432479d8b7718ce2f6c88c4f3f896a429481083cd1ab2357c2db8daf1a86395c6e450a5896a2f0c8528f3f23d63fcc1f9896317862afc5e78c1d21b644bc7f88c511ba6431a79fcbc3157e2f3c8528c1d1472436c8978ff114ee2aa481083cd1ab2357c2db8daf1e7e2f0c55f8bcf214a30746c2912f1996174425a8aa918a230cc7da8ca117862afc5e78c1d21b644bc7f88ccb199a298c4b183f30d3a3d0453e83f312c630cc6508a6320420f346ac8d5f0b6e36d471290d51a7a34944f78de09e8337549148a39194e40841e68d591abe16dc6d78d431ff244dc8d290d51ede368c69e8e211aa634945a78773094e31f486b4fb59c5e40447258acf0bfe40545498a5914ca2aa461f9021079a35646af85b71b5e350c7fc8f191c7a062c4e28f151f6a30347a04f3f9e7e258c1f98a31212237547f98b8315393cfe5e18abf179e307486d912f1fe2333479f8a77186a44d279fcbc3157e2f3c60e8d8521b644bc7f88ccb14ee174425a8c3f1c5e36a472585ff15d23cfc6038bfd05f63cca79fcabf14b23cfc7a09057182e3eda863ca3914ee2f0c55f9021079a35646af85b71b5e2f3c51890911baa2e0c54e4f8785f62f0c55f8bcf16de3e1c706513597862afc81083cd1ab2357c2db8daf1a862f3c8378fb11fe644d481083cd1ab2357c2db8daf14722e0c54e51359baa32345c08b6f0dae14a40d28d2b2269389651c9021079a356465a908d1c4a3e5c6a9508d85f628e45e18b4f0ee642326daca3914b229dc5e19021079a35646af85b71b5e350c88c8db521622d3c3b98f1b218e42369038f09134a3fca852ca7714ca12d45548c3f17862afc81083cd1ab2357c2db8daf1a86436c5e784fb21ba31d47f890a512c60fcc5408a7d211a404c6688ca51ae236a466a90b3211a29f45408a65155230fc5e18abf179e13ec83d8df71886492c56a8c171f7d42ce859911921623bbc5328c4324962b5460b8fbe9ddf37dc16182fb1dde40841e68d591abe16dc6508c611e893bbe5b38a9318923c3e9258ad51f7d41ee4b19021079a35646af85b720f634f46928de118c2041c1619021079a35646af85b71b5e350c7878e0d05f641ba83dcd3919c63d226f0c2c309320fcc4b18a77194e40841e68d591abe16dc6d78d431ff2378469e8d151b4641ec17d87fb1dde409283dd1371ede354c71084a7019a41ec76b4de19a72338c7a44eef951243e425b816b1dde3b5c1858e429ddf1a1c777508d87e6258c53b8a6317862afc5e784fb186e30cc6fb908d09f62f0c55f8bcf186e37dc6198c2707e6258c848508d9baa423469c8de119c63d22846c2c320420f346ac8d5f0b6e36bc6a18d3d1aca34946308107211a1b5c6cc8f0f2232377c858508da0420f346ac8d5f0b6e36bc6a18e0d05f641ba787cb1f1642313c36b51339a9a001a848c243192240841e68d591abe16dc6d78d43147242445908b1f22660bec75b8c4f0dad42965548bc3157e2f3c27d901b203242940808d7119a931d655f9073133a08ec72351e18fd6478276cc353169239aa618cadd1702067462287c1159a3a4425a8c6d0dfe2f0c7f98add191a40841e68d591abe16dc6d78d4321b637f46188af11db232ec31683f708ce00745538ff120de31d47d84c319c2a2d3481083cd1ab2357c2db8daf184e30ec6188fb104c62f8c69e8d2509f2379482cc6d906ee34c4179913584c62d2462f8e6b20b244d2778cacd1de137f681083cd1ab22efc6b98dfc95e33b945788ea69db33b645e18abf179e436c3168ff11a5e007423383f719762e047879137211a2bf469c8ce3152d3b665e18abf179e436c3168ff11a5e007423383f719762e046b89021079a35646af85b71b5e350c7fc8c751eda3dbc8d28da31e36360c72c888316aa1b2c37b8bc31a7234f455f8bcf21b618b47f88d2f197640841e68d5923ca3b647688bbf0af61dcc6368b9f1c420c2470e8d2098eb317c5e18abf179e34bc5c08c8518ea3c6c6254c75991a40841e68d831cb22f1c4418b5518b240f481f816b18ea2c4c82e803d1da94236810908d1e36368c70d8dbb2425423663d83cd1b0639645aa8c59007a05ac76a4afda0420f346ac8d5f0b6e36bc69e8d65177e349462890baa26f32b481083cd1ab2357c7b691a51a7244dc6fc4f0f97862afc5e790db0c5a3fc4697846707ee)) (q (ReplayFast.packedGroup 6 0x3cec6c8902711322aa41e68d591abe16dc6d78d431ff248946138c7d190e404c87f8a5ea44b29e479d8a3922ee2eac61f9021079a35646af85b71b5e350c7fc8d851c42338c7b78bad1a72395c9128f1b1aa635944dc8b4916fd3a3661f92251cad3dd653c8bc3157e2f3c60e8f3b199a22645d58f751eee314483c9021079a35646af85b71b5e350c7fc8f191c7a41cc8e98f151ef241bc78d82e51cae221c91c8197026a3ec47468cbf15e636a47c28ad923a640841e68d591abe16dc6d78d431ff23c6458d8b1921c628ec5f2859f05e641ac3b98d131dae486c6a94ad9a2321dcc56c8bab1eee408490d8d9095b33d4464a8d831442302c56c4e299eea3ddc81083cd17862afc5e784fb192a32446c18cd5001e304456c50ff955230fc81083cd1ab2357c2db922518122f7c87f8d249b230f346ac8cbb094e1ba440a8d531b22360c72c8e291816215461a8e57110e2f226c2ca3922ee2f0c55f8bcf169e1dcc86b8ff31baa26949038f0896ff2dfc5528d849e7728e48bb9021079a35646af85b71b5e350c6448f870dae3cec84691189f2f409c71e9079175641cc7c08aa91f2e379c6a38309180a31826a3ce3d20f22eac8398f811bce28e48bb9021079a35646af85b71b5e437472b91691a8e37ba630d021079a35646af85b71b5e3ec46308f58a04f28e48bb8e3d20f22eac8398f8114f2314455f9021079a35646af85b71b5e350c7fc8f1923a63c5478d8f79204e31447bc8bc323a63c6c71e9079157e40841e68d591abe16dc6d78d431ff23c6478a8a3922ee2eac5e784fb094e32d48bb8b811e7e116492b4f3fa2ee32444dc84a71c7a41e481083cd1ab2357c2db8daf1a863fe478c8f151472160c2948f231d6e3ec46138a54996b375466a8cb5159e41bc79f92391d6e3ec436b8d2b1a25409e6a990271ae22e046488ae121fa0b9453c9021079a35646af85b71b5e350c65986fd0ee636dc88c88e71f720e8c69950fd9bce44645a790d719760bec8378e5721fa2d0a813cc511ef22f0c8e98f1b17563ddc55f8bcf09f6375466a8acf1e7e486c3f58f509bcf22645548a5304b2117464b8de72031486e8e98f1b20420f346ac8d5f0b6e36bc6a18cbb05f61ba48378d831816486a7a8ca3922ee2f0c75b86d71a563c244d28ff29ef338f483c9021079a35646af85b71b5e350c7fc8f191e2a3224643906f24723ec2570d0e3056240ea83cd021079a35646af85b71b5e350c5329078a18f2b347d98fbd09f62f0c55f8bcf1bee436c7f890c715c2298c3f28fe3186e2f0c55f8bcf21b63fc46978bab1ef240841e68d591abe16dc6d78d431ff23c6471e8ad715ba30c45c08b391ea2409c565910917552b2e8e98f151f62354c5a4916b137239ac1798d3114762f5c5ee8887032e302c1608eb09ea330c456e8bc321b63fc45d58bc3188a3fcc5c08abf179e34bc81083cd1ab2357c2db8daf1a86312c7d88f1b1aa62d2413189b91cd60bcc2c18d3116aa360c5108f5118162f5c8374ae19ae22b848c18cbd186e2aa46289021079a35646af85b71b5e474c78d8d8315962eac3e08ef09597354c5658bc3157e2f3c69789b90782344c695859f1da12b2e7d882df2051431e7d984fb17862afc5e78df721b63fc45d58f751eee38f48398f81218e2b746188acb235630c43f28fe91fce04d461b8bab05be31148ed8ebca35746ac6148ba3245228848308c0f1e2146ae56e84592355431e5e18abf179e41cc6b88f850bfe2b82784cf09167e3c2a59ccc371552314416f90169ea33dd47bb8dc11e2313fc5698f109e472e045e18abf179e34bc76c8f22a3572e045e18abf179e34bc828858323563d44791cb4922f146ae81083cd1ab2357c2db8daf1f612b2e56e8cbd0eb230c49144f518fd63b62914cb8117862afc5e78d2f20420f346ac8c4b1e36354c6c189b907822d5437b8ed09f6713ec5e18abf179e37dc61b8bab155238f48398fb318da406c44c8f851f022b3c6218a811efd3d6681083cd1ab2357c2db8daf1a863fe47ac4c6198c242947c386d7000e36646ef8cae96ff2dfc79fd021079a2f0c55f8bcf09f630a464a8c911b0633542138f7e96ff321c85284a71d6e1b5c0038d99195e19ec5a38ffaa14b2f0c55f8bcf0586090c6ea4f8797863e1c7f94bab975645dc51c9021079a35646af85b71b5e350c8528b7f1132433a5bfcb7f1866328479f90a5096a2aa46538bc3157e436c5e790111f66404c8978ff1245229e472b91a91ea245a43f58b8320420f346ac8d5f0b6e36bc6a18ff91b0a2d3c710911923c23dba914cbc321b62afc5e7912f1fe2332c6198c5120420f346ac8d5f0b6e36bc6a1907518063e5c69e8d151a4a368c63e8d531372129c5c18d85169e38842e0901721262b1c9148c3317862afc5e784fb1baa33546248acb235637dc60e82df1e452eae81083cd1ab2357c2db8daf1a86429425a8aa91f6622648675137a0420f346ac9136a2d340841e68d591abe16dc6448c7d22d13d4681083cd1ab20bec2539137a26e354c7144d8597862afc5e790d71cd6481c6ea4b7fa0420f346ac8d5f0b6e36bc6a190a5096a2dfc72b90ce96ff40841e68d591abe16dc6d78d43214a2dfc44c90ce96ff2dfc5e190db1b0a3d447f890a5096a2aa481083cd1ab2357c2db8daf1a8640447d98c271b92449e17d8bc3157e) (q (ReplayFast.packedGroup 6 0x160c22c90509f672f0c55f9111179d391663a8dfc9eff310c7bf4b3f967e3912543ce9b150e3ab26b7cb4b1ca131d663a8d6f1f6645dc51c8bc3157e2f3c863912f1756314483c9021079a35646af85b71b5e350c71e907309f63ef47be8fbd1ade2f0c55f8bcf218e44bc5d590732496431c15a889914f2025c6b78fb322ee28e45e18abf179e44bc81083cd1ab2357c2db8daf1a862b748618625170232ec74c8e5b19663d6c8638cb31f662b745739177147233045e19021079a33147848ff30b0622f40ff92591b0e356c67c8f9b1c1a11f45bc8e7508be0fbc1968cb11b1e3afc8d84f5b9eb6332470686d70a5234ac92c8e6b169e0fbc88c524b9f0a31249254f7d9f02296411d8f7d14ba308c6038c0d249641bc8e98f7919aa3c6c6488d8302563adc294862924b131d65e18abf179e431c8978bab20f238f48398f8f18ea3e026b7cfb322ee28e45e18abf179e431c8978bab18a241e481083cd1ab2357c2db8daf1a8638f483984fb197a196c405899d19aa3e147c08b81192235bc92c81010c4a29e47c782b5238e160c2948135061232ec75b8e0d1c3a31a47bc8cc914ae3a1464b8cc51e0e2cf45a7903522313ece5e18abf179e431c8978bab155230fc83c8e3d20e613ec6fb8fb3186e04d47c48f8d16263e0444c82b5223e28bc60a8a571fc63ac432d880b1f0a471c31286ab1c753ac68638bc3157e2f3c89784fb1bee41e47d98c37056a3f8c52b8c15145e22647de8097026a3e347c48bab155230fc75890c30c4a1aac71d511fa18e38f483c8bab20e62c4c7c082b517862afc5e7912f1f6604d427d8df720420f346ac8d5f0b6e36bc6a18ff91e323c54172911f1786474c78d9021079a431c55f8bcf225e41e47d98fbd1c7a2eac8398b131f02460c6c18d591abe16dc6d78d431ff23c6478a82e5056a04d427d8df718b2366c32d880b1f0a471c6188b389b372f0c55f8bcf218e44bc83c8fb3175641cc6cd8bc323a63c6c81083cd218e2afc5e7912f20f23ecc7de8e3d175641cc5898f812306360c62c8d591abe16dc6d78d431ff23c6478a82e5056a025c09a84fb1bee30c459c90c2a23f41bc0cb8083223e471c6b88f851016487a71dcacd188a0e147488e3b1ef618fc60d8e850752121c726901f223d3ac65e18abf179e41cc6cd4fe39f7a025c3f28fe3157e30240418eb1238e2a2c4058eaa9b3735c490f8f8496732ce488f8d5319763ec464d916b139e2d246428d9b1da5460e15a809709f62f0c55f8bcf1bee44bc2529183111e430c6b84b1397862afc5e790c7225e41e47d98fbd09f637dc5d59021079a35646af85b71b5e350c8398a7714b2267411d8a5d1efa308c6098c07249641bc8e98cd51f0a3c6c6468b8118622ce46c18d531f622f1c462916b139e317c5a48c851ff61b646cc90f91ece206458990391da63d8c3fe8151160235a2863d07917862afc5e790c71786436c7f890a5204e29645318bab155240841e68d591abe16dc55f8bcf20e613ec51c8f3b226a30347c38c351fc2258c7be8cbd0bfe3dd466a8f850dee160c414852917222e046488e2f1c1a3adc864830916e631f46438c051b722d9c5ef857b1a2a3c148d78da29f0f409c89a8c0d14722f0c86d8ff1214a29645d58f87226a2eac5e190db1fe2409c79d8c5120420f346ac8d5f0b6e36bc7148a311ba645a2714cf1b1c52303451c90a514b229dc81083cd1ab2357c2db8daf1a863adc00385291eea3df41f98d85151244627c3cda3175a46946448f87211a14a47108f7507e63df2863cc1d218d3dd65e18abf179e13ec65e85ff24b2335289acbab1786436c7f890271e76429453b8c5120f240841e68d591abe16dc6d78d431ff23c6471e91d31e2a3de478d91351472429452c9021079a2f0c55f8bcf09f6258c6038a5d1efa360c2ff8c9519aa3adc5c08f74a26b44d46198a549eeb2d542944f3ba0420f346ac8d5f0b6e36bc6a182fb0dd2474c8378f1b12c629746c150279786436c7f88bab20f22afc81083cd1ab2357c2db8daf179e38f48398f8114f2409c6668c1d1e7628e471e9079175641cc7c0889920420f346ac8d5f0b6e36bc6a18ff91e32294c08a8f751c7a41e45d590731f0204545298a39113240841e68d591abe16dc6d7902f20da28c48938e3d20f22eac8398f8120420f346ac8d5f0b6e36bc44c8a53022a41b46a18ff914bd3dd678a906d20de3dd46198a549eeb3e1c89a90e30dad3cee79d8f7518c236446f78e57180a0c22630cf7514f22f0c55f8bcf183a3cec51c8ccd20420f346ac8d5f0b6e36bc6a184fb18c23dd453c8bc3157e2f3c60e8f3b1472333481083cd1ab2357c2db8daf1a863fe45728dd521fe3a348588f6f1c4236146348b4f0ee62c249038cfb008e39aa87fca791e762eac81083cd1ab2357c2db8daf21fe321c6508c871e3638a43f58f5099432eb46c28e20a1ff359469c8ce31eda388472b8d8518fa43fa630ccd5170232446308a791552329c81083cd1ab2357c2db8daf1a86328474690b1226e26e49114c6198c2495c72b8c7d190e43fa92bceb70dae14a469592570562446463387731e45409e71e9079175641cc7c088991786436c7f88aa920420f346ac8d5f0b6e36bc86391771472409c7cb902f08ba40641848e1d1d1228c48938f549f2f408471e9079175641cc7c08f9714f2) (ReplayFast.packedGroup 6 0x3ab28afccd919a93f1e1968fc69c6f31d44e08d77177231b466c4bf3870a33ba908cf1d21064844870506597222e5c66e4e05970619bc7354aa1957e395c61a8c3f1542410c7028c2503c241925e7cbf3179d44e689c8bce95bf2b7c5e75145957e451274ece9d179d427e55f909ea38347045e7507f957e41fa8a3d147179d48ce55f9232a49b2afc926520b957e482a8e7d1cf179d48b655f922c99bb2afc66e4dad9b5a2f3a66accd5179d3d3e55f8f4e9aef2afc6bb4ce7957e41927a6cabf1e993e1655f8f84a10342045e74bb9957e2ee28d6c07f235940de24c859f206d311e6488b8708b240ea709cc471c25457661b8ab12035430e31290c310163ad2621c5ff18864572694c67b0aae34a46738bc49b8f2c347b25083979e420c6e38d3b1d453c9e62f8b451e4d3bce78e8ef31c6d438655f90e0979f2afc35f8bce9f772afc7dd51d594a6475285ecaab2179347e4af903099bf337c68f8bad22bd45ae6988ef188623b1a542ca8520353856644812b1d6d312e78a911d1ac52a1654290129c7b38fc5f2507989963b726b8cd3919c635d67988d749d2f29440e58e969a0f12f46834dd594a609646fd4a398aca0b0c7064e5798ea270472b51e39a7a31d409f8daf23c5405663a813f154e30ec80a517798ea27045548c3512c63cf4576901aa22331f40838eb897ff2c8458f8bfe98e72c8458f8c4e960b2c145808f649c03408411190b1058230f46058e0097031fac5c08c8d1cd645e41798c73220537de5b28bc399b63fca5f9cbf3181643da6fed021157e49446e38cdb1a762f3c8418ea2a1e734e46718a969f5b2c8458f8fac9b273a8c6c990f319b1348e2f78cdb1fe547ae63a89c123d530ae61581e11a45400e6488b910b860d0492c90030a522dcc75c4c7598ea37f45e18df7157e2f3c64191111bee320c5e18b4d22ee28e40068a1d1a56356c6ea8b8119223c1c75c8b731fe537566fb800d1a562f0c5a6917714722afc5e78dd51fe626945c18f069bef13ec5e18abf179e37dc6b88cd518862b3c6ea8c7520f240841e68d591abe16dc6d78d431ff23c6471e8c4b1bfa38547788bc3157e2f3c6ea8e15169a2f0c7f989a504c62e0c78382f31b7e4792778cfb1154e30ec16f8ff31de2354c8b58c3111b204ec71c8fed19ca3a4402c8f151442062c6208f5918363e244d28c751bfa38545a6907920420f346ac8d5f0b6e38f48398c071f0229e40cb8ebb17de34f4692890d18ee40340068d2b17063c1a7accf591dea29647bf8a7d214d310627d8bc3157e2f3c6b88cd51886436c16f8acf186204ec7488ca91c7a41e481083cd1ab2357c2db8daf1a863fe478c8ce51e2a3fb42f588d918962a9c7788d5322d637547f989a518762a4c63a8dfd1c2a3c6c6208f83208a30bc6258f1b20420f345e184fb157e2f3c6b88cd518860b7c5678c3102763a445108d831c7a41e46ac8d5f0b6e36bc6a18ff91e32339478a8ca91c7201645538ef11aa645ac6ea8ff3134a31d46fe8e15118a3e4c52992051bf636dc65988a91aad3e4e5e18c4b20420f346ac8d5322d631d46fe8e15157e2f3c6b88dd51f26003469590e31e1210f48124f93969a340a617cf5906d230bc7738f931976074c7f88e591372123c6abcd571e113dfe5678bc321b629dc2ff90251efe2ccc5008ff098630b7c61d8aa7202d3bc616f8c3b1de204ec8144d71957e35c46189021079a35646258d5318ea37f47228c751bfa2bec6618e15178d391681083cd15f60b7c6258f1b1b062f0c7f98d591abe16dc6d78fb11c2a2d34722873b15f6330c5c08c7f1a5e3d6461e82c120b237947fd8b770cf63c1c1798c0b195e40841e68d591abe16dc6d78d431d66382c3158dc8a0b32e0464690589c8b31d46fe8bc321b62bec55f8d71186240841e68d5905be312c6a98e15158e3c6c7228ff11eee330c6af85b71b5e350c7fc813d178e43346c18c4505e6223c8dd906118163ec451d8d2f17b9391657d82df18ea39146fe9021079a35646af85b71b5e31fc7d84e4597862afc5e78afb198635c46189021079a35646258d531372391486682f31b7e444257dcacd157e35c46189021079a356457d8e1523a63c6c6a9916b1f66360c5e3cbc7170204f431492429f673ecc6238a211d21490e8668d2b20752bee63a8dfc9f672f0c55f8d7118ea40841e68d591abe436c09d86ff1f663fc457d924315fe2efc6fc91a518f6321469b90bb17bd490e5e18abf1ae21bfc86d8fb31fe22bec4f6813b1862490c5538c3b202d2bfe81083cd1ab2357c2db8daf15fe31fc64090bb2091490e63a9021079a35646258d53248638546fe5243a2d631d481083cd1ab2357c2db8daf1a863fe49218ce31ae63dbc69c8d2f1ac9490e7228f59178645ac6258f1b157e40841e68d591abe16dc6d78bcf1a5e3594888800d1a56433421e80651c4236dc57b92429a5f2d345eb8d3105e6344a57dcc3d15f53ece62586ff02762afc6b88c3118ea40841e68d591abe3c6c6a98fb31a5e33c485d8aff1bf244ac8d24fb3957e35c46189021079a35646a989b922d6391486682f31b7e3eca697cc6b178626e48b58abf179e34bc5c08c7520420f346ac8f23184e2f0c55f8bcf1a5e2e046b89021079a35646af85b71b5e433463f8c810b0635945aa8d391b063db41608c4715e13c8e5df8bdf1e46))))) (q (q (q (ReplayFast.packedGroup 6 0x294c8ef4ce39bee0f346ac8d5f0b6e36bc70c4d399a72338c6ba4c4b9bee0f346ac8c4a98572ac46154d9f9b3e34e46718d74990332046b74d9f9bee0f346ac8d5f0b6e36bc70c8d3d1b3e37dc1e68d591abe16dc6278d25236a34546d18d531692369474e8bbf17262e5c8a389cf190a155c69789db19aa334a6cfcdf7079a356469e8d5f0b6e36bc6b28d9f1bee0f346ac8d5f0b6e36bc6b28aa7236a34f468a8da31aa6350c5c98b971f76270409f8b8f17162e2419387cd23c631ec85f8c7b236a37dc1e68d591a2a368c6a987cd064e3c6c5c98b971f7604fc76f8aa717262e5c7dd813f17162e245b28c9f201e40ac80a8fd3198644848a34edf9dbe062c8e78c7b1bee0f345c98b971f762e3c5c580070a523e848758ced1dd2428441b90791b05473e8e7914718760b7c8ec4edf96a231ec5538df7079a35646af85b71b5e350c5c98b971f7604fc3808b8f17162e2481590151986451c76f86d7000e14a463990e31f4236fc676911922923ba4529883720f23d9c6c18b3b21423b846b18cd3122a37ea85fcbbf217e30cc5688c9f19860b7c8a38edf0dae001c63990e31f4244645e9914b1fc9367e8f18d151b46367c64f8c7b236a37dc1e68d591aa63e9c0038e549d3b2e4c5cb8fbb13823a7486e4c4fa36a37dc1e68d591a2a368c6a98c4f16923692627d1b51bee0f346ac8d151b46354c4e78c8517262e5c8a38b49189e46d46fb83cd1ab234546d18d53139e2f648da8df7079a356468a8da31aa637443eb8bfb139e32146af85b71b5e350c6cc8819001a377490791191f562efc70b86771c8537766cc800d06ee377436c91b51bee0f346ac8d151b46354c6e88bfb190a357c2db8daf1a862e3c5c58ee916223d8458d91191f562efc4ed8e6c97b3155c7a14c4f99a6335662f8df7079a35645c98b971f7627045c78b89230a335466c8c6d177e2d442ab8b831ff61b647b38b05161e3d826e8c9cf190a2c8458f87fb1ba2313c40c4bfba36a37dc1e68d591a2a368c6a989cf190a357c2db8b93172e3eec4e08b471b4a451c5fd8b51236a37dc1e68d591a2a368c6a98b47139e317c7928b0b17062faa5fdcbbf155230dc74e8c6d150a437466c8d2519aa2fec5c98b971f7627046368cd9230a33525fdccd317f62f643fd8dd117fe241a5eccdf7079a35646af85b71b5e350c5c98b971f7635fc6218bd89b4b273c6428b8b171219744498edf1b4a3fea72acaa717262e5c7dd813f17162e2481590151986451c32e8ede9f4f2d947d3900e9b3f2a9c5c98b971f7604fc6cf8c7b236a37dc1e68d591a2a368c6a98b8b1712197472a8c7b1a2a368c5c78b8b0dae001c2948e0f1af23e847d48ced17a63ba463990e319362c447b0900723722d2c77b51b99bee0f346ac8d5f0b6e36bc6a19149154e46d46a98f1b17262e5c7dd813f0e02446452991b91bb230845f98c1f198605cc7618ec7195632a479a8d630aee3ce25f9d02b03162fcc8754dd997262e5c7dd87011bee0f3478d91b51ab2354c52991b9027e2e3485e91d921d6330c8508ec7065a3762803cc73172e401a72ace55011e3b7a6cfd14718760b7c81451cf97162e2466591cf1ca940ce5869032a0f32e245c690791b3d46d68b791b51bee0f346d18f1b1b062e4c5cb9213228e32245c58b8918b204ac5f18edd011e39528b7d16f1a2a3cc45fc4edd97122e342948ced1b3e0cb476e4ea19bee0f346ac8d5f0b6e36bc7d84be399122e2c5c48b8d02563b7c2948ced1b3e0cb476e521397262e5c9288fbaa36b2e4c5cb8fbb214246d49098cd317262e5c5f19147191237dc1e68d591282153c5c98b971f760a642528e731abe16dc6d78d431ff23c645308be3228e10244a580d117162e247508e9f19862d2462690611b9229b45438c011e2a333478d88e71d7236dc8d986d6a36b37dc1e68d5917262e5c7dd8d5f0b6e36bc85186491f612f8e5c98b9724a23eea909cb93172e3eec90982fb24a2451a909cb93172e3eec9099251228d312e6af85b71b5e350c7fc8f191df2312a54bcdf7079a35645df8d731a7a2a5a7d5cb93172e451c7dd89c11d3a47ca7f6ce211f5a490488c906b16362f928f9cc371562457454291f29d8328ec544911922964572909d21319123b045a78fed19122e2c5c48803168e204c72a86d7000e383c6a68e431dee2c447d54fed991237dc1e68d59242e3fb436b80071a9a2f8c8da8d3d1abe2efc2db8daf1f6219245714ec197162e247608df7079a35645c98b971f761c0436b800721c631cc8758be31abe16dc6d78d432232375470c4ec19dbe023c72a51b5a36a2c3c7604fed99122e2c5c488131ca946d67078c4f1def2c045818ef6a4272e4c5cb8fbb2426468290bcb8b1712485a909cdf7079a484c6098b93172e46d48a38c111fda3c6c6c18b89171a3b6c6448b8b17123f7c0864edb8a8a3b6a7efcfdf1dbe023c72a4fed97262e5c6118fed1f76300c8cc8baca36b2e4c5cb92511f75300e7f68da31a2a34f460191b5183e484c52b8b93172e3eec4e08701151a386c4ed91e0a4272e4c5cb8fbb05f649448a34bad971e2e246d18bad242634547108c5f190a34f48da8c8b18ae2c246d592489fdb2e4c5cb918b1f7545c65c98b9724a23eea90bcee10d12485c50e4e9d97262e5c8a391711d3938e66928bbf07e647aa618ceb51502) (ReplayFast.packedGroup 6 0x381a6a5cb971a95425684a902099df33bc8104cc7998e4082851d0a320414946928902095932b24810518ba316408251fcc75147d427e5c7909e99fb31d467e4a919522408284ecb8f213945466fb9150a12f37dc84b512da25a4082874cc7521d13abe6258eaea22b445481050d19da643428d4cdf723513e467698f909a433b4c69051dd9da6477291ccc75247141fe5c7907ea34346848104abf9bee2afc72351a3a346408287acb1121e948ce5c79232a49b2e3c926520b971e482a862cdf7218944ee6fb913aa34f469c810505b9da6416a8c2d185204144f689e9020a2a7454c81051bfa37e4082916cb8f2459443e588910ea38737dc8e15165a2ca408254aca95026e0a747114cdd971e33726fdced31bf5374e63a8dd2a14342848105047a08e408279ecf3d2041360e6c18f1a99a337dc6684e2f9bee38ba796cb8f1e593dae5c78f6a9e572e3c7954f69971e3da27eecb8f1fb9354e6a98cde9aef2e3c6bb50c1962243027a5cf4b20413d4e7a9902097732e3c5dc4e3198ea38c26cbcc4b1b2d2e4e63a902ca05731d4815502998ea40a280ecdf72039406e6fb901aa03337dc80c4eed9da63bb26cfcc75202d3b9e5888ee69dcb3cd477250139bee404a879d0f309bd37065cb8dc09d6b312c75a4ead98963ab2755cc4b1d5539ce5cb8e729d4f3cd47534ea59e6a3a9274fcd9f1d3d3a6e6258e9a9d2b367c74a4e8f9da63a3a743ced31d0d3a0e5c98e82a0eb41d45e84c43971e40846658e3720ca008c6214feba09a3faa606cb971842307c6e04bb39766408278dcf1b19bd2a5e5c78a9721b543966fb90e4a02337dc8089019186e30347f8834d0aa64202701cb8f213a39aa606cb8f1772436a83aca6914de41d2527d021149e26746068e02a2bb37dc26d915c98b72c3462d8d1e9b8f322c8268b831b8d457e8c59020952f35dc55ad06519b1346e55a8d1a9b473a8c6d78d4321bd3d8658d8b191ec135d664882431d6d41de63a907121ee333c91c8e4ea09f2e3c6438c5f1d7215943db8f6b191a413a79ac3792041312e4a590209f7718548104b97853240825c9c779204143ce22290209b3f03448104df79382408263ac13f20412c4611190209da71c048104b0f961e2c447694c2599ce3092810d021079a35646af85b71b5e31d470c8d70981304f47354ea19906172c7284b8f971e3a846048df7079a35646af85b71b5e29646cf8e1921e5367e6048d9f180e2e4c5cb8fbb027e48e479a8c4a9b3f367c6fb83cd1ab2357c2db8daf1a8641ba5c7cb8f1bee0f346ac8d5f0b6e36bc83b8e191ae92e3e6048b8f1b46296454b8c0717262e5c7dd89c122bd2e3e6cf8df7079a35646af85b71b5e350c837515f92c630d455491771c5e457a6d1cc0914ee317c5a88c7f1b462e3c3658cd313b64792669ccd31812367c6fb83cd1ab2357c2db8daf1a862e4c5cb8fbb235a41ba5c7cd9f171e2e2462e8f669b47368c6048d9f1bee0f346ac8d5f0b6e36bc6a18b93172e3eec7948c13161e32dc6698c1920dd368e6d1916e996f32dc5a28c7f181229dc69c8df7079a35646af85b71b5e350c5c685451a9e302453b8d391bee0f346ac8d5f0b6e36bc6a18ff91e322e4c5cb8fed16160c4470b9149215a2f945818efb038633dc7709171228d353e6a988db0782353c453848919da383c6df86f71bd23c4c59a91190cf63c9270bcc7321f200345128e17166237fa794cb4518fe2d4462f8b8f17123ebc794848917122e346718b89171a011c33f8ee299c72f2c4e983b91dc530266cf8df7079a35646af85b71b5e350c8378df7079a35646af85b71b5e43cc70c8b93172e3eec09f8c0921e634f46fb83cd1ab2338c5df8d151b463c6c6af85b71b5e350c5c98b971f760a640688223168a42e462590cf032e2f846a99217221e03b46698e0b1bee0f346ac8d5f0b6e36bc6a190b9219e43cc69e8d151b462f846a98b93172e3eec1118c4b19c62efc5a28197242e443c0768cd318fe317c71386e924a2451a713cb51171e2e247138c131f5e122483c4e0b9b06302c87a89411c16308461e8dc1228e072c40a8e9f099e3962604cd652472312c6048a571e6b0e1479a4be19bee0f346ac8d5f0b6e36bc6a18ff91e3234e485c8fed1616433c625819721e634f46718bbf168a317c5a88d151b463c6c25e867b17c23a5c6c182a51de142e68798d3d1bee0f346ac8ce3177e31fc62f8b511a2a368c78d8d391abe16dc6d78d4317262e5c7dd8b8f171230248d18a572142354c79a8d83195242e45c98b971f7637dc1e690f31a7a34546d18d592346354c6718bbf097a2d145f550b99c4242e483a8c5b12be29446934ef19706155c8818ef097d72e0c62f8b51161619ec5f58be699c743cc6fb83cd1ab2357c2db8daf1c32350c72b90ce9d2f2f847055217972e2e4c65d83f712ce451c90b8cd29c172e5c5c98c0b1c4e03d41608cd3228e485e64192169c4f2e4c5cb8fbb0446389c70580ed184e30f46699217228d2f865c98b971f76088c6fb83cd1976389c0768cd30782129c6c1914718162f82528cb93172e3eec1118cbb0b16382c61e91469a73367c69c8df7079a35646af85b71b5e350c8374d39a1e634e46fb83cd1ab2357c2db8daf1a862e4c5cb8fbb0e02433c6038a510c563cf474b8aab1c3134e65c98b971f761c042a38d3919c6)) (q (ReplayFast.packedGroup 6 0x38646488dd515be3174337917aa043359432491991bda40848518c2118522efc6de8d9f108a35f45518d2514c631f452c5021a1da408252cd1451a9d43d669c819d212a350c7fc8f191df2299c78a8f6d200632ec53190f51a72298c65d819d1a8641c485a90030812296469c8f6d212a350c65d910f20de013c2048a63190e41c485a9003195a3abc77c8ff91e321e5c62e8803163d3abe7578bbf246641fc65e8a8694b3372452c899d225a08ec53e8ffca25b34e48968e9b1afa41fc5df50f59e3a0bec40a906f21ea34e460391a3218246fc51850f5a19e43d45888b42a1eb065c5df8d591afa2f3487a84cf181a072c74f4a319afa2efa8d1cd39180e258c5408ffd977e3ff46be4eaf9ab235f45e684a51d5d443e7fc8f191df2299c8878f1494c732ec84a8d431ff23c6477c8a671e2a3db4374812b1e3a41bc887d1ad219e03b488750959ae23db484a8d6516922f0c66f8a630db234c41798ea094c735c469c8f6d19be2f0c53190951aca2d245cb91a3146228cc8018d431ff23c647fd918b169237945bb8b83214246847838d7d1826160c45e8c951ab6413a8c5cf6f10062efc8c58c5d1f223722531ce191ae13db692890829edf3fe452f8f6f1eda298c7a48d7e94cf299c53690cea12f425c5fa4dc18dd20bec6af8e2b1afa216c6e08a891476411c6058b8f216131ce0c5902aa1b33704605906ea07b20c466852339a72357c6a985b720062efc9198bc3191a2e1c6488cdf20a240f481d903f0db214a42088d391b5e350c7fc8f191d721edc5bd8d2521b228ec6398ef91a8a358c84a8fb118be3ebc60991a09ac7358c67e8d711a86379470c8b471baa317267ecfb1155a33f2919cbc315be34e46af85b71b5e400c5df84111a8641c485a90e1189237b47d88b83234e3c7491989a516923c1c1798dbf147634f464e8a9c9a7b35c469e8d150b6e36bc6a18e1920de45dc8f28df89bdb19248554c11982206fc7fecc4d1b812dc67fd8b711ff942664869098a15f3c6485783cd1ab22a7a857ca77215e37b4639800c9bdb29a46f68ce1216a29dc8578dd3157e3c647fc8d431752482c5a68bec9bdb29a453b90af1ba62afc78c8ff91a862ea46d785b71bda420c85a920b169a402c51f8b4d170e482c8828e51001a34ac59a88cb1c8e380a59ad0031c5528fe36591e51ca2393c63b8d67147e2fd2805cf191ff22afc6a18ba914d229dc8578dd3216a2d345c3920b2016441478c8ff9157e350c5d48a691ba642d45a6920b1ca21b2c53b90f9215d4416635845920a1402e36586f720162cd48824deda16a482c64190031c56348c2538ded19c232446ba91f1167e14a26f6cc831bda28746df8d5b1d6e28e46498f2a957f2afc6ac83cd14d242d45808cdd249a40dc7b8524d92c6459281bca77215e374c6398abf1ab20f345348b0119c23c647fc90b5245a40dc6b38c4321052c066e98abf1ab20f3453490b51e323fe453b90af245a2e446398c471c6e359a55fcf19157e350c7fc4abf9b5e357c2db4a9f9abe16dc6d78d431ff1374e78c8dd31ff22a7c1e68f1d14d242d483f823b133a2afc6b34a9f9e323fe46a18daf0b6e35646af4f3da03640646108c1f02022a5c05b8f3d153e3d4a6e9cf191ba62c045d48daf0b6e357c6ac83cd1e3a36bc2db8d5f1ab20f345e18a69216a3c647fc8a77215e46b47b890031c5631cc54482f3249a420c56d90e1170e2d3484e8e471811374e6a18ff8a48b2d3484e8e6ca49b1b5c006865d249a47949228e4f1ba62fd25c4cd59079a2e2456d8d4b196e43846be8cc3178d2c0678c8d671ff1475e6a28e2096072c0c58091d6961f2c3c790516b91ea19fc8b54d4f97a23adc36b85291a563a845e14b8d923a2a5a8b5d16b1ff534e669e8d70a2df35f46a950c381da430a819c793206530665668c490cb63d4a861cadb01062a5c48e90c29c0f35641e68cbb094e162c7034cb7988a3cd2794c023152d2c7e5e891451c9138f663f8b4d170633fc7508f070db22ddc6f24b21969a170c67f8e6aa007400c64192512105400e6fe8bd1178644e45a68b83200637f489c8cfea0073c1c7358ea1134a152c8018ade9c0f3c747038d7c98bb31745908b1f1c79317688c8b1b163238f27b3cc49152133ae5858cea9713427485a4cd39c5616da68fc5b71b5e350a52acc3314a946de3f58b8310262f448db8e0d15be14a422c925897a310445e14cdf8e421e8456f4f8f94de42d483f8f8e9c47400c6704ea188222e0c7358f070b86269492c8f6a99ff34ac67f51f18b9647c47504e478e822f0a89cd09d02c6021489c90b49e6b0e146774ef398760b7c8ec4b9784c62f0a82dc79720b5346e0be8bc2987f30fc6fc8d1aa2ef395c8678a59180e45da5c7c6491c9d312e8418e37004641926fbcbc3188e159456f4a45975243745fa502d85be30ec8ec4c7598ea29148164c2b9bee30aa8f9cdf723e53b066fb8ec09863312c6184e37971e38da861cc4b21852a1e6258a869e373c6c5cb8ef2950b37dc54250bd98ea42f2709cf351c25325e7698c96a3ab3b4c8ea4dd59da6375280bcc75202d46b68d69020a3b331d48ec4af19e6a2bc286ecdf721b9426663a9098a33346648105061972e4182539cdf714e531b66fb8c6c9f1f37dc7c75167a2ce40828a2cb8f2289458e8b1902096c32d848104e07972e) (q (ReplayFast.packedGroup 6 0x3dbc88182c118ba38048308ff69b4735f41528b14956334e485a8cdb210631145668b491a3644e45c88baf117a3adc851904719521e6458a8d7d177e312c71b8f5320c9372e69c90831abe2efc2db8aa9189630dc5428c431b5e350c6e44ff78a8e372258ac8db0782151458a4a5f9a36297c5a48bd694bf41d46a18a6f14d2297c6d785b71abe420c7fb8b9111b6346c15283c10a8a372c58a8bc29b972e442a283c12272236c10c8ed09fef35f41608bce94bf297c6e58ff6948b2ea46258a44972334e46b88f1d1d6e34548018b9717222d245588b49172e2e4489c8eb718be400c6d78ba90b6e38ac68982f30b0634c46e38bd717d2368c6b3909718f2368427c8bc29563350c70c8f6515623fe478c8a6b21a23172558cdf91c562f5c7d2cff91e3229ac62e8a53122a416c7d24f6596922e0c89c8c5f0db234c482682f31e0e39ac0ad8f65178632344d28f6a9b47368c86d907f2272344c1798a3718322a5c62e8f6f1562136c61a8e2e9b4741c47514b919a7235c45c88b4722723adc62f8d152006377c5c18e0522060bcc6328c8b1ff62a2433d8e2b0b6e37e46d78da31a86386486d8f6f24a641fc8e14b91968e44e469882f3172e381270fcb5116163c7c5e5800ca2072c2c33791031c3d3d8e87c86cb1ca12cb67b08b05165a3d8a75bceb7170e2e445e18c7f168a44e45cb90591bca13e45bb8f0705e636fc7d48a892012403275bcadf178631fc5a2913917062e5c4d28f0705e636fc7284e0d9786383475b856519222b7a5bad0eb05e53c264b18dc89f8f41bc83b90c31d453a3e2bb8e8e9af3333c8388e4f15b72a9c61d818b15b5436662690d89f4b3e948374b799786348c89c8b83027a45ec56f8c9116f204f436b85291a5635e47e38f0916ea3afa5bcce0d16f22dcc7848583117a3f1c8be4d4fa2722d246438bc31706353c689813d22f632446958f2ca12f425c5d4514583ae458a857cd151a71334e5198d59079a400c6698a64946729946af85b694cb29ac6d78d4294d729ac53290ce946f28dc51990ea962f42bc58b4be9a15e2fa28e0d11d0b6e36c46ac83cd200638aa88eca671b5e350a6d8d11d1b6144e666691392382451466f90831e3a400c8388d431e92391c5e18d431ace2ea4522902d1c9e457462f8b4918f213e46f28d290db20ddc7108dc717fe35aa7a4ccd31b5d3fde7a48ff695b70b7c71850c3a18646b46e44c6d9ae231b484a8ba91ac945166b88ea3216a451484191c11e3a2b6c54b9139199a48b45be8c37196635c485a91452106470478e8adb20ca2df471b8e191b5e16dc89c8ea3152e48b48708b87191a2f0c73e90c3235a372273ed0031c56391c7b78b4918be04f473e4cb394e62ab48628a85047637225becd391ae244e485a914521063a8c8e08f1d15b62a5c91690e1170e32348018d15175237e470c8e2b1c8e04f484a8d6518be2d245e18b7d1ede39f64e791d10db234c421882f31cfa2dd47f58e7e96fb3a8c78e90c3235a37227d2d1ad219d425661d8aa705be40a2916cd431ace31b45d451c1a38248b485a5003a006102478e909523823e9284ad09517a22df284ad0951b5e16dc6af900303ca2f046598ded170634ac2cf8583173242546d785b71abe400c0f28bc108123c745aa8f2d116e43ec3748dfc9bdb3c240608bc29733400c2048f1d089e2e6484a8daf0b6e357c6be8ded17062df46658bb715ce2b5c6708d3b0b0622f49088d5b197a2f0c62690a323322dbc2368e4f21b134ee84a8daf0b6e357c6f68b7d17a23e945c1900303ca2f042048f1d219203045e14bb79bda2edc7518d3b152d2ede6f690951b5e16dc6af8d7d22c6400c0f28bc108123c745c18fa516fa43845e88c471a562edc5e15003a12a400c5d48daf0b6e357c6f68ea3159e32b454b90411ce637b45be8cad21c232448208ea3152e2b3c5e88fa5170642545cc9003175236bc2db8d5f1ab240fc294862920a140fe70a862924b240fc2c18fc51b3a2f0c0ce8bb724022f0465d89010f222f3475a8c31045e0ad40ac9093171e3a52739cd7d1282153c2528c0d1ce6365c7568a8714c208ec57c80e520262b4c54d8a990a4e43cc5268a74995b2b3c65690951b5e16dc6af8acf22c635f46f68ae519c22df45e88fa517061ba45e189a5147234b48644cad98323c72567cded216a42548018ba920fe41045728acf15da2ba46564d3b95ca2b3c5768ae9195b338485a90951732400c5d4907f1e3a2df45e88fa517063a8c6d785b7195a34ec4d290c905e622f46ad8a3919763702820cf1d1bda3a8c8708d3b15822df46488bd11f4a2e0c65687eb208211648bc8c471f322cf47e68d2b1faa2edc8648b0716e61f448aa91b696fb49448414f2982f63ca27d2d0b5228a49448414deda12a2e648018ba920e237b47274b999bfa2f0c5a48cdf173237f466f8b49190e2f0c491900318be32b46988fa31f4a3ea48738b71151213e45bb8b7d16f62e0c67c8ca511a533e678388bd03fe356c67c8f9b1d7238346378c9122062b7c585815b056e39e473b8c531e020bec027900097330bcc5cc8ea10db12e665a4892321ce2ddc5cc50959a8641c47518d3b1ae234e484a8d431ff23c6477c8a671e2a41c485a8f6d20062b340ce90211ae243d47b68c87212a350c7fc8f191df2299c78a9071170642d45a491451a9e) (ReplayFast.packedGroup 6 0x3faa88ad115183e405a519cd59146536c66d88d599ab2400e1e68d712006311471585b71b5e343c84a8d64987730ec0c58e30988b343c6228e4f154641d451d90b505e63c2c6bb4aa39ae22a8c6878c451c9e35945e78d152272437c85a8d771e160bcc6a88d4d19e636fc78b8ff9169e34ac6408327148a2c0c63d8b0e9a5735c47fc8b4f161631146878f171546393c86f90b51aee3c2c695859f1d4635946d785b71abe2b045e78e47027a345489c90831ede430c78e8b8117862b7c15290ef03f2309a7fccd71188a343c78b8aa31c9e437c85a8d771e160bcc6df8d651ff22ea49228d71188a343c78b8aa31c9e437c85a8d771e1634ac2cf88bd1b0e0bcc7d18bcf1c8e44e462a8fa51d8e3c725e1cd711aee3c2c45e8d870b06343c6228d651b5e16dc6af8bc3179e391c09e8b831a2a420c75f8b15115235f47ae8a210582302c65e8dd69e1735c46228bc31c8e04f45c18d152272420c6878e6b1e162d344d28a7319b12a8e6b88d0f188a393c6b28e47027a2e0c68a9139210629e478b90751512372485a82f3188639ac5a68ba8984f309c1608d7c988b391c09e8b831a2a44e48418c3b05be31147358aa32051311645e8d8705e642546d785b71abe356468a908305be30ec6228bc3179e391c09e90a3198e33bc6be90eb195228643b18b1518ea3afc78e88a9091e2e4c5e08bcd148221f474150959ae2345484190951c313fe67fc8f1914d63454841907518ba42d462591f2979f2b046b88d0f179e3c5c68a9083188a32ec61d82df198e3b948518b8d1ae22f3c68a908305be428c1e08d7d1abe16dc6d78e18971b3c745c68ea315722aec6f98ccf1ab235f463a88c50b9e43dc5e686c91f7632e25e7cd711976391c09e8d152106343c5e78d152106311465d8d0f230a41c47278c3b05be331c5788d791b2541c668a90831a1e41c44628fc720ea2e22838cd711a1e345484190951aca36bc2db8d5f1ab2461465d90711afa3a8c2528d4b14422a5c7e38c0d123a277c7094bcf9e3a13a43eb83c1184e3a8c5e78d7d1abe16dc6d78ef31ac9309e6b88bc31706345489c8d0f21b6309c87890db1aee34548418c4517862e0c89c82df15b62bc47728a9719b22bac4d2904721920e145ba50f19aca43c40068d2b1cd63c2c5a689a51c6e2ea2878cd7121b634546878d651c9e36bc2db8d5f1ab235f45e690f1175238dc625916320c943c686d8c2721e234548418c4522722d345fa8b4d227231dc7284bf597ea1d447538ea5158e436457690e122f231ac7284c279ae22e0c68a91392106343c6138c37187635945d48b4d1c060bcc6df8e50971b34548418a0117192e266b88d0f1a2a420c84a8d651b5e16dc6af91851d462e246368a969c27384c32b8bcc9a2b34e46b88d0f1a2a400c83f916f1e3a2f446fc8ba91b7a2efc7158d431aca44745328e1916f2162c6be84a51ff23c6465d865d182241bc91c8f1497a32f446b88d391786400c6918e2b0b6e36bc70c8d0f1aca320c89c8b83169a2c847838ea124b20bcc56f8dbf21324032783cb4d1706400c6918e2b0b6e36bc6a18c8322721b2c2a58583201a39ac78390751762388a691cd2322722e0c09e8cff2339348e64191391a4638340038dbf22722d347284ec791b63b1c1968ed0a2df34e48b7907f1a2a400c8db8e2b1bf2320c5e18b8317a21fac8bd8b4d21ae2b7a8dbcd2322de2f0c89c8b83236d45be6b88d0f200632ec17d8815094e45bc8e08cd31aa638ac6ac85b7179a36bc6a18d651ff23c647739003214245ba773d06f1e2a30e460586c91dcd41fe6b88d0f200641fc8728df7094e45bc8e08cd31c5616dc6d78d431aca3fe478c8a5521423c52872d07f21ca0bec6fb50e5a1ca2ab45498d6714ce41fc80190ab159a2b145638df7197645bc83090d9010241bc8678c0b154137de83f8bd1170644e45e191b7a36e37dc5b98d2b219145be37484a722dd43966b88d0f1e2d41fe801907f1a8636bc2db8e2b1abe3c746878e4f18662ab48728d6716f2040432e8e070b1641dc6be8ea3189a469c54b507f9e3a41d485a8ea320fe3e3c5dd9075216a41fc7518ff91e3229ac5e891ad047626747b7913d22a632246118c1f18ba469c80e8b4f0cde2a5c8708af921ae32ec7554bbb9b922eec8628c19152d43166b88d0f218a3c5a7c7d075216a41fc7518aa91f1e372411d8f3c972f395c78491c29e5311741f98dc89a1f343c7948d3916922e5c89c8b91175e160c62f8d0f1b8e22f46ad82f31a56400c68d8e2b0b6e36bc6a18eb71a2a37e46438c471c1a41d454482fb21c245dc8584f299a723adc68a90031a3638ac6fc9083186e2aa42db8daf1a8641d485a8c4b18862a146e44d0f9ae2400c68d8e2b0b6e36bc70c4d1b9722346c89c8b49175e343c7948d1b1ff631946358f651ace41d45608a5f1a9e420c89c8d1b1722317c5c18baf22f2440c17990e100463b0252fcd711eca3adc5d48e189e5335c433d8d4f21063d9489c8d1b17223adc5a48baf05e638646b38ba920ea3b047948ea29a9f2e442538d4e9ecb2e447b284a71a9d3d9668d8f651d6e297c85a8dcb1692346c89c8b91175e22f48e88cdb1562368c5639083188a42d475b8a3722c6109c62582571752350c86c4a37969244e45c88baf05e628ec5f48a89146e2e0c7518eb718be2a5c870922d191a)))) (q (q (ReplayFast.packedGroup 6 0x2d445a28c7f24a2354c7b191d70cf642745b88f9521f21b6284ed09d1fe5475e7b18be91abe16dc8eb8d771c422aac48a905b1b5e350c6e48a4f1da615dc78a4ed39da646227b1cc8324a2354c5a28b5118be3d8c5c1855722053d8e63f8b451ec6320c9288d531abe16dc7108daf1fee405c8e88d99001a47926bbc9db213a436a55acab51aed3e560be8f949907357c2db8c83187e34e48578ccd1bf245446d78d4318662ab48098a851526372483a8a7f14fa2a045668c33155a404c54990dd19a2459c4e28e31158a3d2c7a78a331e1d3d3e6738f4e959b2b348b38db120ce29a4562902894d329a453e8561184937e66418bbea15f38646af85b71b5e350c69c8c83215e37e45568c33222a29e48b290172052330c63983271c914596559916494f334e46af8c83215e29e46fc511597d2357c2db8daf1a86320c8578df91a7229e488a8a5514ae405c1938c8894ab295478a51159aa6192488a4a7998662fa47108a79217a3c5253cce2114f22e12644cc892156428466190031c2a44cc6ed4a7994f240bc88c4a6994d22a047a68c491ea534e66418d391aca3ca46af90af1bf233345dc8d5f0b6e36bc6a190af1bf238646438b47199a2e5c80b88031a02023c7a14bb99772349470c4f2997d2357c64190af1bf234e46668e211abe16dc6d78d431c323ca489d8bb31b92072c8a94d259abe16dc6d78d43168e43745cb8d25202e31e44018d0116e23fca680cd991a02362440c80131ded34e66418d5f215e35946fc8d39190a076470c8d5f0b6e46b46d78d43190e2d1c64190af1bf23c246af85b71b5e350c5a38c5f1616377c6bb8c351a8a470c81e92529bbf405c6ef86d91b32340482686d71c2a400c8a28cdd191a4822784d165202e200c6ef8d991a02362440c80131ded32165dc8f571abe16dc6d78d431aca2d1c6428f091a620bcc7024f099aca377c80b91651c3132166af85b71b5e350c5a38ab3202e32144018ddf1b3234046c4881900263bda559cab3186a3c24717908120353c264438f089def3bdc8428f20a2cb35148b2525383ae2ad28d6d1ad12463fca8d6ce19235a350c6af85b71b5d46b65a38d5f190642bc6fc91ad190e351480b88031bbe1b646cc90f910321b5c92991fd21b546b68d68d5f0b6e47ac6928c87168e317c87386d91b3243e436b8c931ed21edc75c8c6f192a34448018ac91aa5439e6af85b723d634945a390e709f23fca8d6ce0505e634c46ef901722cb41d45548c351cae470c7178dc922ca46b47258f850ba147f617d91fc9a8b395c7844d399aca34e45dc8f571abe16dc6d78c831aca317470c4d399aca34e470c4e2197d2357c2db8e211a8a49048294d3997d2357c64190af1bf216dc69c88931aa644446d78d429a73321c5f48d5f215e37e42db8daf1a8634e48888d5315822d2468982f30b0634c47b484f91bc9475e5f48d5f0b6e294c7d691d698bb2fa46af90af1bf2350c62e91111aa62d2468982f31a622a245eb8ff7202d2ece5298aa9192e37245d983f31d1e3c52888cc5d04b237545298c971e2a2e165d98dc8992743e46498b8522222cb46468f6a9a73357c8578df90b6e31746928d3918563722840c1d72101320e84f8be91abe16dc6d78d431906386461c8cc314ae192480b8d53027a2d345c18e6b05e636fc7364c3997d2445461c8d53202e2abc5858d06955f2b3462e8aaf14a640ac6cf8c21208e3cd450c8a4098e719246a94a5794ae31ca70ccd5f0b6e36bc70c4a5794ae2d82639d2391e292d861c28b60a22b2a9c88a8c731e2930e661c91d894833c545208e869907427c5f48d5f0b6e36bc6a18d6518fe2d1462f8c831c3e330c63f8b451ec62fa46af85b71b5e457c7fb8d53202e2f5c6cc800d23c9387e62e8b831c3d320e5f48d5f0b6e320c6d78d431aca2d1462f8b511cfe31fc5a28f6317d2357c2db8daf1772317c5a8915f1fee354c80b89cf21463fcc801817d16e2231436c8d991b1245ac5828819161d39fe62e8b0b1cfe354c8518a911ece400c6148dad170e18a45e5903a9f2b2c2c62f867b097a2dc436c83771a6234047f58f949cff2c2c63f8b451ec62ee433d84bd21463fcc801817d16e20a941bb8d311a023e567ca8431002639fc7ff8e7a9907359484f8c831c7a248c7ee91e49c7b38f478f4c8397d2357c2db8c83168a3d8c6a28e21153e357c2db8c83168a3d8c6a28e211dc2405c6d78ff6953f354c6d7915e9a23224c6884d599ab22a7a62eca3318b934e669c8d591c71296e6ac8a5a9ae32b8c6b84db19b62410a6b9cd591ae52efe6ac8bbf1a7145468a88d709be735646f950679b62419a801d0031b0538fe5198e3e9abf35646af4d539ab2354a78acdb114663c52692cd251a71386670c8d70a2bf35c45198db11a8638645558dd51e2a457c6908dc89fef350c7fb8d71146636c470c8aab1a86294c5f48eed23ba2da2688cc5f0cf612f46888ffb0db20ddc6988feb15823e542188e7f1ed23ffe4548ffe9acb35646b88d5f0b6e36bc6b24f1f99063f7478f4ff78c563fda86dd0db1fe13f765608fdd0019405e6ac8d5f0b6e405c7b74ee19126317c6418b5117ae19744e786d91b32362440c800d161e3b845828b8721362e144e78c851ed205f48b5509b8db22f5c0be889321363fcc66e91851771405e6d78d429c2b325470a4feb8cfe) (ReplayFast.packedGroup 4 0x47548088c21183e30dc50c81cb0aae333470a8f1a94ef29dc6af8d1f1b912c5e58d8c8b17ca296c12c8a53192e2c5c8888d5f1a3d296e58c8a5b1c7e16dc5d38f18a067320c62b90329917320c64590e31ec23cc40068a25213e315c586903107de386465e8b4b190233ac6818ccb064e451c8748d52997b32f46ac8f18997b2c6c6418b1921c6427c62b8b0d20621e4c65e8c5b193a2f94645906b14a637cc64190e318b642848014df39be63c540c58dd5217a37ec80a8c21183e245450c8f1aa13f427c6ac8f18a13f427c70c8c8b1e2a48e480b509f9906438c8508c5b2005332e665909e9917320c6458b191636438c7908fcb001a35947988c7f168a2a545868f27170e37d47964f31990635cc7984a7794ee320a58ccb191905322e6458c8296372c6c641ce1919062efc5f48aa718be30ec6638f1498bf2efc16f8c82977f320c5df8d6518be329c5a38d43199a11ac55a90db1eae3fcc5c18d3124a2440c6a98c650cf62dc26a1cca71aca2efc6a18e18994f35946418bbf194e357c2db91f3199a2ad47ab8e191b5e31728f9cbbf23e6388255ac02302f62ad26a1cc83155230dc6af85b7150a36bc6a18dc918863492698c7eb17061b6469882f31db22ebc7868b6d1ed147ce6418d5f0b6e47cc6d78d42977f38646b28bbf1906)) (q (ReplayFast.packedGroup 2 0x320c2c14b1b990628925f2cb1b17c9320e7b08c829acb35945568c8a986735946198c8a9acb322c6418f61144a38646b290e3161a29dc72b901718ae2c645a3880319d640c258ccc8316322c6c6458fcb1c3229dc72b90172066359444c8a6f1552438c36b8be514b62c5c529845d2352045464b8d532032) (q (ReplayFast.packedGroup 1 0x296c6af85b7169e36bc6418b1b198635c46454a5b94b62f92641cc831c0930ce6458c331aca2a128d4cc332352322a58dcb1b1789395e72b8c8a9907) (ReplayFast.packedGroup 0 0x70c8a771866333472b91a9202e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2040000002000040040050000004000000460000020040400000400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2040000002000040040050000004000000460000020040400000400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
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
  exact peel_all [8,34,58,66,77,101,102,106,134,160,162,174,186,205,234,241] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b38,b50,b51,b53,b67,b80,b81,b87,b93,b102,b117,b120]) rfl
