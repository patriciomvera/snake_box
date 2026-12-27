import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 24740957921293)) (leaf 1163737994057491022556762914902)) (.fork (.fork (leaf 4391269) (leaf 67627817787491)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 4391291) (leaf 1025081454921766890906921844766)) (leaf 87420906365063)) (.fork (.fork (leaf 99516339658901) (leaf 437468783299)) (leaf 460288582399)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 69825498701903)) (leaf 58186665)) (.fork (.fork (leaf 42334217707533) (leaf 53025075)) (leaf 56351433))) (.fork (.fork (.fork (leaf 51809779796) (leaf 911196409186092210183895384112)) (leaf 461765157637)) (.fork (leaf 4276535) (leaf 62128917192721))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 440556167885)) (leaf 1104319288879598739917588643902)) (.fork (.fork (leaf 53332690051161) (leaf 139104664461493)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 762606125262424593148619816980)) (leaf 45631544647683)) (.fork (.fork (leaf 53823291506) (leaf 33538661785629)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 42951385169)) (leaf 137997233119347)) (.fork (.fork (leaf 4587981) (leaf 4440525)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 43756789853) (leaf 22541666164743)) (leaf 55056939)) (.fork (leaf 101716972740661) (leaf 4424081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 5014111)) (leaf 635)) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 31338833174537)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 70927023743041)) (leaf 639)) (.fork (.fork (leaf 68727060930605) (leaf 1105924)) (leaf 69827109511255)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 679)) (leaf 138005018599603)) (.fork (.fork (leaf 124802288099427) (leaf 443777786579)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 76424849481731)) (leaf 4456927)) (.fork (leaf 11545476112387) (leaf 112711552966797))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 4243755)) (leaf 434515632827)) (.fork (.fork (leaf 7194383321030331514884) (leaf 4325715)) (leaf 4506085))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 139105067032699)) (leaf 131407277777123)) (.fork (.fork (leaf 4522431) (leaf 95115071037483)) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 54712833)) (leaf 53332690001951)) (.fork (.fork (leaf 137997233119323) (leaf 47380054034)) (leaf 5021748))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4325753)) (leaf 599)) (.fork (leaf 95111849844781) (leaf 62129856700463))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 4] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 87421577519247)) (leaf 473846227747)) (.fork (.fork (leaf 40132468775) (leaf 4424089)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 985452865374135659451705769998)) (leaf 61026049810447)) (.fork (.fork (leaf 53330676293663) (leaf 99517815234611)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 467671458581)) (leaf 457066963705)) (.fork (.fork (leaf 469013799703) (leaf 1208304440598833875863278780520)) (leaf 61027123585039))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 56154801)) (leaf 4399639)) (.fork (leaf 18143888236565) (leaf 4407751))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 51132995575837)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 107211712913411) (leaf 4522395)) (leaf 4301323))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 990405230067978467210733617168)) (leaf 114912724066449)) (.fork (.fork (leaf 53332555767837) (leaf 112705378295877)) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 4342045)) (leaf 4440531)) (.fork (.fork (leaf 4440475) (leaf 4465183)) (leaf 4325717))) (.fork (.fork (.fork (leaf 4424153) (leaf 4211019)) (leaf 95115071070253)) (.fork (leaf 935920755438411884356153589818) (leaf 64328208916533))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(incC true 24 49 8 (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 141304358985967)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 136904835915945)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4489695)) (leaf 99509896388659)) (.fork (.fork (leaf 136905775308983) (leaf 53332287348761)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 945862961526514563876414799934)) (leaf 4587977)) (.fork (.fork (leaf 4391295) (leaf 135804250415303)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 66528037642341)) (leaf 4456921)) (.fork (leaf 136901614297269) (leaf 134702322065461))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 70926889607277)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4587987)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 4260137) (leaf 134702859460661)) (leaf 822024830477183337389646970892)) (.fork (leaf 4588027) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4391293)) (leaf 4522397)) (.fork (.fork (leaf 140204578660475) (leaf 58384705)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 4571561) (leaf 43435608825863)) (leaf 53332287332425)) (.fork (leaf 4276533) (leaf 4505999))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 767577834835439091427274178582)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 4538769) (leaf 136903762043093)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 452503003883) (leaf 4522393)) (leaf 136905775440087)) (.fork (.fork (leaf 65424633258023) (leaf 4292941)) (leaf 62128917192783)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 53328528793617)) (leaf 4325759)) (.fork (.fork (leaf 53205321) (leaf 12644987756547)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 42145980485) (leaf 66526963769429)) (leaf 931005867666333555936184696888)) (.fork (leaf 4227405) (leaf 140204578693311))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 827006209981051255601953849358)) (leaf 54532587)) (.fork (.fork (leaf 22541129293831) (leaf 141303956119769)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 1109252612881106658073752371264)) (leaf 4260161)) (.fork (.fork (leaf 122609976598687) (leaf 103916265447477)) (leaf 4506023)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 57596769)) (leaf 98)) (.fork (.fork (leaf 68725718556701) (leaf 22541666164741)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 4374835)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4227429) (leaf 4522489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 62127843418185)) (leaf 121509793341517)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 53332287348821)) (leaf 53582199))) (.fork (.fork (.fork (leaf 54139323) (leaf 55974555)) (leaf 40134925950983)) (.fork (.fork (leaf 45636067449) (leaf 123709085573321)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 136905775440055)) (leaf 68725718556749)) (.fork (.fork (leaf 44535388905489) (leaf 58039191)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 54352341) (leaf 4522453)) (leaf 473443525411)) (.fork (leaf 70927023611969) (leaf 57826173))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 226)) (leaf 39033266823171)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 72018481422339)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 4588003)) (leaf 4210999)) (.fork (.fork (leaf 137997098901619) (leaf 4473257)) (leaf 136903762043081)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 72019286777859)) (leaf 35736342749201)) (.fork (.fork (leaf 58384725) (leaf 737863646672391243276268879882)) (leaf 4227441))) (.fork (.fork (.fork (leaf 4424185) (leaf 4440571)) (leaf 911196409186092209084383756336)) (.fork (leaf 55530505150469) (leaf 4342033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 120406925860891)) (leaf 69827243729007)) (.fork (.fork (leaf 4407791) (leaf 2163392811492445440261135065858036871672676356)) (leaf 69827243728959))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 127004935774343)) (leaf 62129454227497)) (.fork (.fork (leaf 57105189) (leaf 87421711769627)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 85218258280459)) (leaf 53778831)) (.fork (.fork (leaf 4210971) (leaf 4366867)) (leaf 55827081))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 727958917284696616160911966214)) (leaf 85214231765019)) (.fork (leaf 1188499817268455153417153937504) (leaf 106115288703145))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 17044242358287)) (leaf 69825364418591)) (.fork (.fork (leaf 120407060602907) (leaf 990414902064898750246649167888)) (leaf 65426915254343))) (.fork (.fork (.fork (leaf 4424193) (leaf 58384753)) (leaf 4522491)) (.fork (.fork (leaf 4374813) (leaf 49259331630)) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4456895)) (leaf 98416693764227)) (.fork (.fork (leaf 48051224604) (leaf 464584073995)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 4538779) (leaf 4538849)) (leaf 4571537)) (.fork (leaf 130) (leaf 1267728283084220669928156954752))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 35, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 54628696190)) (leaf 69826572574767)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 141304358772959)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 4424189) (leaf 1238016210762704572061983604852)) (leaf 136904835801289)) (.fork (.fork (leaf 4489725) (leaf 136904835899561)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 455858856691)) (leaf 46732801122309)) (.fork (.fork (leaf 4522423) (leaf 43433863536647)) (leaf 56859399))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 1084509830141125496230477217846)) (leaf 56892171)) (.fork (leaf 4211023) (leaf 4456897))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 116008879808643)) (leaf 4407759)) (.fork (.fork (leaf 51407077454) (leaf 4440501)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 4489723) (leaf 139103322218709)) (leaf 141304224555201)) (.fork (leaf 128108608643271) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 42280214599)) (leaf 56171187)) (.fork (.fork (leaf 688339998553290462583100424198) (leaf 70927023824991)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 625)) (leaf 119309428007063)) (.fork (leaf 121506572230797) (leaf 4243757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 69825364353055)) (leaf 85214231748619)) (.fork (.fork (leaf 55531042021381) (leaf 469148033815)) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 4374811)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 112713163448397)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4407687)) (leaf 4276567)) (.fork (.fork (leaf 623) (leaf 112707257475149)) (leaf 54335955))) (.fork (.fork (.fork (leaf 55450203) (leaf 4440477)) (leaf 445254361817)) (.fork (leaf 121509793800269) (leaf 37933755179011))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4538829)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 140202833862871) (leaf 577)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 51132727140421)) (leaf 133605897429091)) (.fork (.fork (leaf 25840603750407) (leaf 30239724199943)) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4374817)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 57662313) (leaf 138005287166179)) (leaf 4309291))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 67626072694811)) (leaf 4391251)) (.fork (leaf 56908557) (leaf 95110776053773))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 54319569)) (leaf 123710025162959)) (.fork (.fork (leaf 18143082831881) (leaf 58219437)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 4227425) (leaf 891386950410734484999266664520)) (leaf 140202833862815)) (.fork (.fork (leaf 56187573) (leaf 4407695)) (leaf 471966950177)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 54155709)) (leaf 40134925950981)) (.fork (.fork (leaf 444985893593) (leaf 66528440164409)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 56367819) (leaf 1257824460501553204927940493436)) (leaf 53942691)) (.fork (leaf 140204578824383) (leaf 4260175))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 1247918824308831417896466317432)) (leaf 114912724033613)) (.fork (.fork (leaf 4489697) (leaf 1049843277800703140339202981928)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 56679153) (leaf 124807791796355)) (leaf 454248047345)) (.fork (.fork (leaf 448207512287) (leaf 841863304062557166928214392852)) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 137997233135739)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 125909316690019)) (leaf 4473223))) (.fork (.fork (.fork (leaf 4374827) (leaf 72019286745091)) (leaf 91819355463811)) (.fork (leaf 47830836371463) (leaf 139104127590573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(incC true 27 55 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(incC true 11 22 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 26941055115281)) (leaf 61026049810471)) (.fork (.fork (leaf 109411004637315) (leaf 673482905652448238364382052364)) (leaf 34637770743823))) (.fork (.fork (.fork (leaf 52828443) (leaf 931005867666333557035696324664)) (leaf 69827243532351)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 51129505521691)) (leaf 4211015)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 136905775325399)) (leaf 4456887)) (.fork (.fork (leaf 141304224751841) (leaf 26940249612297)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 35738356146207)) (leaf 140204578889919)) (.fork (leaf 53331750035473) (leaf 136904835899593))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 99513654517813)) (leaf 24740152582149)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1109271653573455062323789299776)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4473337)) (leaf 58384685)) (.fork (.fork (leaf 136904298930329) (leaf 4489665)) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 56695539)) (leaf 124808194449539)) (.fork (.fork (leaf 99515801968661) (leaf 4506057)) (leaf 4538835))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 14844950634499)) (leaf 4596271)) (.fork (leaf 4424105) (leaf 470624609051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 1124119076801887445271303995462)) (leaf 80823433846787)) (.fork (.fork (leaf 69827243728991) (leaf 4571575)) (leaf 1267728283084220674327277207680))) (.fork (.fork (.fork (leaf 4506029) (leaf 441898509007)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 4235779) (leaf 85218258296859)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 66527500738633)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 4473239) (leaf 4260167)) (leaf 4538755))) (.fork (.fork (.fork (leaf 476933612333) (leaf 127008828350631)) (leaf 52231030431771)) (.fork (leaf 112711552868493) (leaf 1223161534459014884901141201006))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 50467438656)) (leaf 5014110)) (.fork (.fork (leaf 4243837) (leaf 117110136348821)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 58384681) (leaf 40266702889)) (leaf 469282267927)) (.fork (leaf 70927023825015) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 100615985504407)) (leaf 66526426865737)) (.fork (.fork (leaf 4522451) (leaf 34637770743847)) (leaf 4456919))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 454113813233)) (leaf 70926889394241)) (.fork (leaf 91818818592899) (leaf 136905775554793))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 53328528777233)) (leaf 35738356211759)) (.fork (.fork (leaf 4227337) (leaf 16084304263614980227)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 2698708711537573147103288501221146424141955106)) (leaf 4555181)) (.fork (.fork (leaf 4456839) (leaf 57432909)) (leaf 66528440164439)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 112706183602245)) (leaf 62129453998121)) (.fork (.fork (leaf 4358513) (leaf 86322064891931)) (leaf 4391255))) (.fork (.fork (.fork (leaf 435992208065) (leaf 70926621089889)) (leaf 127005875314855)) (.fork (leaf 4227417) (leaf 135804653068439))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 472235418401)) (leaf 72019286728707)) (.fork (.fork (leaf 4325683) (leaf 34636696870927)) (leaf 4522465))) (.fork (.fork (.fork (leaf 42817151055) (leaf 55531042054213)) (leaf 448073278175)) (.fork (.fork (leaf 57613155) (leaf 4227381)) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 123709622395033)) (leaf 140204578857083)) (.fork (.fork (leaf 4530727) (leaf 4588033)) (leaf 172))) (.fork (.fork (.fork (leaf 57793401) (leaf 107212249784323)) (leaf 1054795642494563965795006758954)) (.fork (leaf 46734143692805) (leaf 58384765))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 28 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 125906229502117)) (leaf 4342093)) (.fork (.fork (leaf 35738356211743) (leaf 70927023808609)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 101717107974297)) (leaf 53332555767885)) (.fork (.fork (leaf 443643552467) (leaf 4555255)) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 4571565)) (leaf 4497955)) (.fork (.fork (leaf 4334095) (leaf 4555261)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 66527500640313) (leaf 48932092846089)) (leaf 103915996995637)) (.fork (leaf 70926621089897) (leaf 134702322573365))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4243797)) (leaf 35737416605737)) (.fork (.fork (leaf 4276601) (leaf 138005018534011)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 4563499) (leaf 55237185)) (leaf 53330676293649)) (.fork (leaf 4473255) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4555259)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 4555179) (leaf 836910939368709853920291733522)) (leaf 8246941245443))) (.fork (.fork (.fork (leaf 58384741) (leaf 4292989)) (leaf 4456943)) (.fork (leaf 4506001) (leaf 792339658304644129070137147424))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 1010224359954776731096469012504)) (leaf 100615985488007)) (.fork (.fork (leaf 57056031) (leaf 985462537371051437238592258062)) (leaf 807196751205625974773244248070))) (.fork (.fork (.fork (leaf 467537224469) (leaf 7147429601283)) (leaf 43432789811215)) (.fork (.fork (leaf 35737416622125) (leaf 4260113)) (leaf 140202699579551)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 460154348287)) (leaf 4506061)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 69823216607263)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 62127843434573)) (leaf 101717107974313)) (.fork (leaf 62127843385361) (leaf 44025258081))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 133606166782051)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 4374801) (leaf 4358443)) (leaf 4309293))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4407723)) (leaf 4358525)) (.fork (.fork (leaf 120406926319643) (leaf 4407779)) (leaf 130305886822477)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4292929)) (leaf 4342025)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 4571583)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4227369)) (leaf 4260105)) (.fork (leaf 841863304062539150880236142612) (leaf 136904298930389))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4473271)) (leaf 56531679)) (.fork (.fork (leaf 55614063) (leaf 30239724216359)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 653673446877058986332691415044)) (leaf 4292939)) (.fork (.fork (leaf 127007083520135) (leaf 871577492225609516479219892256)) (leaf 4276579)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 1084492905179650891422031331382)) (leaf 54876693)) (.fork (.fork (leaf 4276537) (leaf 140202699514015)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 140202833862863)) (leaf 42336097181701)) (.fork (leaf 99517816021045) (leaf 55530236715013))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4374793)) (leaf 135805189939383)) (.fork (.fork (leaf 4473317) (leaf 121510330736797)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 52642485)) (leaf 66527500640329)) (.fork (leaf 95117218521101) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 67627683438643)) (leaf 45501833335)) (.fork (.fork (leaf 50601672770) (leaf 118207768879239)) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 53221707)) (leaf 26939175854089)) (.fork (leaf 4432411) (leaf 4440549))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555189)) (leaf 70926889525345)) (.fork (.fork (leaf 49796268086) (leaf 105014032031887)) (leaf 671))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 70926620958809)) (leaf 443509318355)) (.fork (.fork (leaf 14844279480323) (leaf 713101823203226734181224775704)) (leaf 4342113)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 123709890863261)) (leaf 4301323)) (.fork (.fork (leaf 4571573) (leaf 4260209)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 4588005) (leaf 112705378295821)) (leaf 1188499817268446144018875940960)) (.fork (leaf 437334549187) (leaf 478410187567))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 29140078338053)) (leaf 80814775779332)) (.fork (.fork (leaf 31339772813353) (leaf 4571571)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 708149458509379421723259224078)) (leaf 4407743)) (.fork (.fork (leaf 4473319) (leaf 53975463)) (leaf 133606032564323)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 66524816023605)) (leaf 48934106603603)) (.fork (.fork (leaf 136905641205941) (leaf 69827109511223)) (leaf 55024167))) (.fork (.fork (.fork (leaf 4407775) (leaf 97318390276241)) (leaf 95111044505643)) (.fork (leaf 4210975) (leaf 451160662759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 113810124955783)) (leaf 35737953558581)) (.fork (.fork (leaf 70926889525313) (leaf 53331750395921)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 460020114175) (leaf 85214097530899)) (leaf 35737953542169)) (.fork (.fork (leaf 1208302022488926717672722595944) (leaf 1188490447982663666200514658400)) (leaf 138005152948451)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 34638307647519)) (leaf 57645927)) (.fork (.fork (leaf 70927023349823) (leaf 123710025113807)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 4456857) (leaf 4489645)) (leaf 111610833232003)) (.fork (leaf 53332287348809) (leaf 442032743119))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4211027)) (leaf 35736342732817)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 1247920940039705221737177874552)) (leaf 55433817))) (.fork (.fork (.fork (leaf 4243787) (leaf 119311441764563)) (leaf 87421443301511)) (.fork (.fork (leaf 4325697) (leaf 140204577906811)) (leaf 470356140827)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4309289)) (leaf 139103322218701)) (.fork (.fork (leaf 4243795) (leaf 4374849)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 450892194535) (leaf 58384671)) (leaf 123709890928845)) (.fork (leaf 4243835) (leaf 817101480593356630685620125706))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 26 52 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 57252663)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 138003407790235) (leaf 461630923525)) (leaf 4440493))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 123709085573325)) (leaf 4587989)) (.fork (.fork (leaf 112713566101581) (leaf 119311441666201)) (leaf 57731139051561)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 26941189365801)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 1010224360840251973481320742936)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 44531361898505)) (leaf 66526426882133)) (.fork (leaf 4538777) (leaf 4227433))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 38521659407)) (leaf 55401045)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 56875785)) (leaf 58384669))) (.fork (.fork (.fork (leaf 53598585) (leaf 451026428647)) (leaf 4407719)) (.fork (.fork (leaf 4522497) (leaf 56924943)) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 4424137)) (leaf 70926889607285)) (.fork (.fork (leaf 464852542219) (leaf 18144022454287)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 4571523) (leaf 87421577420827)) (leaf 4325755)) (.fork (leaf 4497955) (leaf 4391245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 122609976631495)) (leaf 123709622493385)) (.fork (.fork (leaf 4440533) (leaf 457335431929)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 475054334761) (leaf 95118293082253)) (leaf 136904298930377)) (.fork (.fork (leaf 58022805) (leaf 70926889590881)) (leaf 18144022454295)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 118210990497927)) (leaf 4391279)) (.fork (.fork (leaf 4391239) (leaf 66528037642313)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 53286355050)) (leaf 4596271)) (.fork (leaf 655) (leaf 4587993))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 124808731320451)) (leaf 139100905971885)) (.fork (.fork (leaf 4292909) (leaf 125908377215173)) (leaf 57269049))) (.fork (.fork (.fork (leaf 4358521) (leaf 53332690001999)) (leaf 122608365592731)) (.fork (leaf 1158785629363652716749034520660) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 135805324288227)) (leaf 57088803)) (.fork (.fork (leaf 95115071037453) (leaf 141304224768237)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4555237)) (leaf 4210991)) (.fork (leaf 138003407855771) (leaf 4260217))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 53188935)) (leaf 665)) (.fork (.fork (leaf 55220799) (leaf 4292891)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 140200686117023)) (leaf 58006419)) (.fork (.fork (leaf 139103322218653) (leaf 4489631)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 911196409186092210184164016176)) (leaf 127008023044231)) (.fork (.fork (leaf 53330676293661) (leaf 62125695688749)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 1163730740281207899548793618518)) (leaf 62128917192777)) (.fork (leaf 4407711) (leaf 747768376060085868192602603534))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 139104933028021)) (leaf 1044890913106887354177939357734)) (.fork (.fork (leaf 67626206978075) (leaf 4563499)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 881482221023039860632889884708)) (leaf 4588001)) (.fork (.fork (leaf 123709890896077) (leaf 585)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 13745036271621)) (leaf 4489643)) (.fork (.fork (leaf 575) (leaf 53332555702301)) (leaf 58384727))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 119311307448473)) (leaf 250)) (.fork (leaf 48856629288) (leaf 4456873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 1242968575345848894931856703606)) (leaf 68727329169461)) (.fork (.fork (leaf 44964896879) (leaf 140204578889967)) (leaf 4260129))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 4260111)) (leaf 106114751766673)) (.fork (.fork (leaf 113809185431687) (leaf 931005867666333557036501762104)) (leaf 4555265)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 475188568873)) (leaf 99509627953173)) (.fork (.fork (leaf 58203051) (leaf 4268551)) (leaf 40134926016521))) (.fork (.fork (.fork (leaf 4587983) (leaf 69827243663455)) (leaf 653673446877058986333161201670)) (.fork (leaf 85214097530891) (leaf 18143619719177))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4506027)) (leaf 141304358772929)) (.fork (.fork (leaf 123709085573265) (leaf 4342101)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 4227393) (leaf 85222151577731)) (leaf 436126442177)) (.fork (leaf 136905641238745) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 95118829920301)) (leaf 121509793849421)) (.fork (.fork (leaf 44) (leaf 137997098901595)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4358445)) (leaf 112707257376845)) (.fork (leaf 4473315) (leaf 1104319288916514748262167855166))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4456937)) (leaf 52883652708)) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4260159)) (leaf 118211393167559))) (.fork (.fork (.fork (leaf 4489629) (leaf 478275953455)) (leaf 4407783)) (.fork (.fork (leaf 141304358969569) (leaf 56515293)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 62129722662957)) (leaf 29140078370853)) (.fork (.fork (leaf 4473321) (leaf 46173003905)) (leaf 4555191))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 1143928535577249675704961974350)) (leaf 55958169)) (.fork (leaf 931005867408065628105368862776) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 4407707)) (leaf 615)) (.fork (.fork (leaf 56548065) (leaf 55040553)) (leaf 4407803))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 26)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 4456905) (leaf 55531042086981)) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4211043)) (leaf 55253571)) (.fork (.fork (leaf 127008828317795) (leaf 29139004465157)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 447939044063)) (leaf 452368769771)) (.fork (leaf 4555177) (leaf 4276531))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 55810695)) (leaf 86322065793051)) (.fork (.fork (leaf 135805190037703) (leaf 85221748859011)) (leaf 4227357))) (.fork (.fork (.fork (leaf 4538837) (leaf 57809787)) (leaf 906244044492244896076461097006)) (.fork (.fork (leaf 4211071) (leaf 106115288703129)) (leaf 4555199)))) (.fork (.fork (.fork (.fork (leaf 4276551) (leaf 43433863553039)) (leaf 4391267)) (.fork (.fork (leaf 647) (leaf 643)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 66524279136309)) (leaf 1109271653573455062324326301760)) (.fork (leaf 473577759523) (leaf 4243813))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 452637237995)) (leaf 53331750395977)) (.fork (.fork (leaf 47834058006599) (leaf 5021876)) (leaf 4243739))) (.fork (.fork (.fork (leaf 4374829) (leaf 109411541508227)) (leaf 4342043)) (.fork (leaf 118208171548823) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 53385567)) (leaf 4260193)) (.fork (.fork (leaf 117111747322053) (leaf 135805726941411)) (leaf 57730333745161))) (.fork (.fork (.fork (leaf 4292987) (leaf 767577834835439091427274276902)) (leaf 56138415)) (.fork (leaf 57039645) (leaf 4227453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(monoC true 24 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 41743278143)) (leaf 101716973658265)) (.fork (.fork (leaf 4506083) (leaf 62126769446957)) (leaf 727958917284696619459446849542))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 128107668971721)) (leaf 70926621139049)) (.fork (.fork (leaf 53332689936415) (leaf 66528305913909)) (leaf 4210983)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 432904823479)) (leaf 141304358985975)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 57219891)) (leaf 4506063))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 57072417)) (leaf 114912858317001)) (.fork (leaf 68727597867061) (leaf 66526963769431))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 66528440148023)) (leaf 4424161)) (.fork (.fork (leaf 53565813) (leaf 99509359386645)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 455724622579) (leaf 466060649233)) (leaf 46843117578)) (.fork (.fork (leaf 641) (leaf 473711993635)) (leaf 141303956185305)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 1138976170883411369896697168012)) (leaf 58384717)) (.fork (.fork (leaf 40133852274697) (leaf 57629541)) (leaf 4276563))) (.fork (.fork (.fork (leaf 53926305) (leaf 1267728283084220674327277469824)) (leaf 4456953)) (.fork (leaf 4424129) (leaf 139105066262651))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4456911)) (leaf 437603017411)) (.fork (.fork (leaf 136901614280873) (leaf 4366867)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 16084238292916330507)) (leaf 4530727)) (.fork (.fork (leaf 4325729) (leaf 54499815)) (leaf 40133315338245)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 1143923699357457876775989264462)) (leaf 4407731)) (.fork (.fork (leaf 4489679) (leaf 140204310323383)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 61027123585067)) (leaf 134705544077493)) (.fork (leaf 747768376060085868192602570766) (leaf 4440565))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 58384719)) (leaf 4309361)) (.fork (.fork (leaf 54663675) (leaf 58384737)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 50064736314)) (leaf 629)) (.fork (.fork (leaf 123709085556881) (leaf 4555257)) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 58384687)) (leaf 52822711)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 54843921)) (leaf 53002939))) (.fork (.fork (.fork (leaf 4342099) (leaf 103915728511021)) (leaf 112713566560333)) (.fork (leaf 4555201) (leaf 463107498759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(endC h 47 true (by decide))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4587991)) (leaf 4424149)) (.fork (.fork (leaf 112706183635021) (leaf 140200686117047)) (leaf 4473301))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 4456951)) (leaf 127008023060679)) (.fork (.fork (leaf 4571549) (leaf 1129071441495734758279226654792)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 70926084087873)) (leaf 645)) (.fork (.fork (leaf 62125695672361) (leaf 106115557138605)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 57285435) (leaf 443375084243)) (leaf 70927023743073)) (.fork (leaf 35738356228129) (leaf 55990941))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 4505987)) (leaf 4522421)) (.fork (.fork (leaf 130307497500845) (leaf 46734412161093)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 1049828770395719859609753681960)) (leaf 130304007577645)) (.fork (.fork (leaf 4432411) (leaf 4276581)) (leaf 105015642742935)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 29139004497941)) (leaf 134705812644067)) (.fork (.fork (leaf 64328477483107) (leaf 120406926254107)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 46574649350)) (leaf 4555235)) (.fork (leaf 58384761) (leaf 4391257))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 66527500509225)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 53017886822) (leaf 649)) (leaf 4358451))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 30239321546759)) (leaf 4325661)) (.fork (.fork (leaf 53332690018391) (leaf 4456903)) (leaf 4391243)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 53689057392)) (leaf 464718308107)) (.fork (.fork (leaf 457201197817) (leaf 119311441272983)) (leaf 4489627))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 55630449)) (leaf 4571547)) (.fork (leaf 53959077) (leaf 466194883345))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 128108474425541)) (leaf 54303183)) (.fork (.fork (leaf 4276503) (leaf 23641312026627)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 4374837)) (leaf 39035280089091)) (.fork (leaf 52212482138) (leaf 70922862583841)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 100617327796375)) (leaf 70926620958785)) (.fork (.fork (leaf 70926889607261) (leaf 1158785629363652716749034913876)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 42334217674757)) (leaf 85218258313243)) (.fork (leaf 70926084153425) (leaf 58384657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 4334095)) (leaf 123710025212113)) (.fork (.fork (leaf 134702591025205) (leaf 53332287299657)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 601) (leaf 1188499817268455151218130681952)) (leaf 4440573)) (.fork (.fork (leaf 53008689) (leaf 4276569)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 4538781)) (leaf 54494462076)) (.fork (.fork (leaf 105014032031895) (leaf 68726792429613)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 136904835670185)) (leaf 58383297)) (.fork (leaf 76425118900227) (leaf 70926889590897))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4440499)) (leaf 4227373)) (.fork (.fork (leaf 123709622493337) (leaf 112706183602251)) (leaf 54680061))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 133605898084451)) (leaf 4276521)) (.fork (.fork (leaf 22541129293829) (leaf 138003542139035)) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4407683)) (leaf 95111849811981)) (.fork (.fork (leaf 34636696870935) (leaf 99509896421429)) (leaf 4571563))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 4243741)) (leaf 841863303177095435342177665044)) (.fork (leaf 55073325) (leaf 70925010083873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 476665144109)) (leaf 57449295)) (.fork (.fork (leaf 44535523156041) (leaf 15971647750865510403)) (leaf 40133315338247))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 43891023967)) (leaf 4456961)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 7129)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4465183)) (leaf 52229017165851)) (.fork (.fork (leaf 141304358985951) (leaf 61027123585063)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 127007486189767)) (leaf 99513654485013)) (.fork (leaf 16079734143533146123) (leaf 39192829977))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4473299)) (leaf 68726792233005)) (.fork (.fork (leaf 1044890912811712427400822308902) (leaf 97318389293101)) (leaf 4391281))) (.fork (.fork (.fork (leaf 54696447) (leaf 4276489)) (leaf 67627683438675)) (.fork (leaf 58384693) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 1158785629216065251710269030484)) (leaf 4555247)) (.fork (.fork (leaf 4276565) (leaf 4571559)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 122) (leaf 114912724066501)) (leaf 4424093)) (.fork (leaf 101716973494325) (leaf 4456929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 56335047)) (leaf 455456154355)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 445120127705)) (leaf 135805190037671))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 140204578824415)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 4407767) (leaf 140200551833759)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4292961)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 461496689413) (leaf 113810124972175)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 4325659) (leaf 57990033)) (leaf 653)) (.fork (leaf 58399683) (leaf 35738221977645))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 54893079)) (leaf 139103053652125)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 137996964618331)) (leaf 4268551))) (.fork (.fork (.fork (leaf 4292893) (leaf 841863304062557166928214507588)) (leaf 51944013910)) (.fork (.fork (leaf 464449839883) (leaf 4456849)) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 127008962797667)) (leaf 134702322458677)) (.fork (.fork (leaf 4292907) (leaf 4309347)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 123709085556937)) (leaf 103915996749877)) (.fork (leaf 140204713140347) (leaf 1129071441200555326253214793800))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 43354087511)) (leaf 4309265)) (.fork (.fork (leaf 17043571204103) (leaf 827006209981051255601953849414)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 39058595863)) (leaf 120407194820635)) (.fork (.fork (leaf 66527500738601) (leaf 657)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 70925010329689)) (leaf 4210987)) (.fork (.fork (leaf 55528894341157) (leaf 53762445)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4292897)) (leaf 990414901474535384244131266576)) (.fork (leaf 583) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 134702322327605)) (leaf 99517413531813)) (.fork (.fork (leaf 453979579121) (leaf 4505991)) (leaf 4506089))) (.fork (.fork (.fork (leaf 4325757) (leaf 35736342749209)) (leaf 4473241)) (.fork (leaf 631) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 53332555735117)) (leaf 69823350956063)) (.fork (.fork (leaf 51132995575877) (leaf 633)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 4571585) (leaf 130306155323469)) (leaf 136901614280857)) (.fork (leaf 747768374289135386171611070478) (leaf 55417431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35b66b28d691ada169455f8629126a032c6a18b01051202246a585471752325416c4d4b8e3e169455f8629019624d46a54d6d9ad2359449a85a501962eb45d98d6b85b2324435f4d658e3e35a612388fb05122a046b38d6916da2dc46b24d699ad20c3c40588fb07060a24570808918d2151a6b4c11509ce25f46998b6b13ae318c632854715c21b9c1c1880a9acf2dbc5b98d65964234cc4eb8d63910e25f26b0cbdd15d1357e1998411094535762ba88909ab334d45978d391ab212dc19983c5055606d46a7878302aa3504162860f0681356e24c83b702522094593864f01d6296c08489669aab126464e8c971aa9356639c85b91aae00e416281550c5a353c25183c5082212dc1a08d1706ed355e4c38673140a22446a64d55968600dc3518d538d7e2ea416c4d5188c2151a6a7c19709e61bac2ba8d4d8836336c11b4d4b8d7e350c64d8b010a8e0a240444d49851601aa6a2ca7b1a89351e3708d45904211d26a1cd4317522ec416c8c9315c1350e35f8c9119320b645d58ae09a83343c6898d3f891e30d441c4d3d986e30ec69dc48f1a1a20e269ccaa91a6f289469acb2f073d34ce3ba86489a631e242e54d2f874a172a696c91f0b9534ae2ca85ca9a5328ac2e54d278d1e172a692c2af0b95348e41885ca9a43121c2e54d1f807a172a68ecaf30b95346e3a685ca9a3309c42e54d178b9629b40f74d158b960bc40f74d138b9613340f74d118b9625840f74d0f8b9607d40f74d0d8b960f7c0f74d0b8b9612844344d098b96033c4344d078b962b144344d058b961c8c4344d038c7e1b32680c2570d9933fe3f286cc99fb26d44344cfb8c3e21a267cc23b10d133de57d886899eb1d4c4344cf386f221a2678c8f310d133be2b0886899db21dc4344ceb89ae21a2674c10510d1339e3df886899cb21a44a784c899c721a416d84c899c321a442e84c899bf21a457284c899bb21a43a184c899b721a446f84c899b3172c10980f699af172c1f980f699ab172c00d80f699a7172c5a780f699a321a443983d8999f21a426a83d8999b21a408183d8999721a44b283d899932a5c3664cc78a561b32662c9c30d99330e31886cc9983104c3664cbf8d9a00ec1754cbd8d9a23ac1754cbb8d9a155c1754cb98d9a05dc1754cb78d9a279c1754cb58d9a195c1754cb38ae603da658c19501ed32be50180f6995b19c407b4cab851e03da654c81101ed329e1fc80f6994b008407b4ca3896a03da650c0f715ae256a64fc0f706ba256a64ec0f70a7e256a64dc0f713a6256a64cc0f70c82256a64bc0f704b2256a64ac0f70876256a649c0f700c6256a648c0f71632256a647c0f710f20f62646c0f709b20f62645c0f7020e0f62644c0f712d60f62643c7a10d9932161da86cc990724cc3664c8187b2168c07b4c7f87b2071407b4c7d87b228ec07b4c7b87b21a8407b4c7982260f6263bc97b07b131d62f283d898e708541ec4c7187ea0f62637c01d07b131b61ec89cd000131ae1ec8251000131a61ec84350001319e1ec805d000131961ec876b0001318e1ec838f0001318628a81ee98bf04f40f74c5d935607ba62dc61903dd316611a81ee98af10640f74c55807e07ba629caf903dd31463a881ee989f0dd40f74c4d80f607ba625c2f703dd312643881ee988f134c0f74c4583de2d8c2e54c4383de1f1c2e54c4187a207ba61fc1ef14be172a61ec1ef05c2172a61dc1ef0982172a61cc1ef15d6172a61bc1ef06d2172a61ac1ef11ca172a619c1ef11fa1322618c1ef0ade1322617c1ef03261322616c1ef14021322615c46f05d530a604d82ea984f2a3c1754c258df20baa611c32105d5308644d82ea983f1af42644c1d85ae132260dc4c90a8a21a260cc4c90c8e21a260bc25f0991305626482a110d1304e0f7815712b530460f789c512b5303e0f7863312b530360f7824b12b5302e5a082ea9813066c1754c07940e0baa602c67905d5300e14b82ea980320541754bff88da0baa5feca8b05d52fee37982ea97f30c741754bf791260baa5fac2eb00f21b325f9c2eb14de1b325f8c6d305d52fbe17582f30d992fb617584cf0d992fae17580fd0d992fa617585d10d992f9e17581f70d992f9617583e10d992f8e1758b610d992f8617587c50d992f7e17585c30d992f7617580ed0d992f6e24d82ea97b316d44ad4bd783aa256a5eaca4d12b52f4e167895a97a321644ad4bcf895e256a5e6c0dd12b52f2e569895a97931ccc4ad4bc7962a256a5e2c76d12b52f0e1c8895a9783256c40c80f6977f256c04c80f6977b256c54680f697771bdc4ad4bb992b6226407b4bb792b6048407b4bb592b617dc07b4bb392b6101407b4bb192b600a407b4baf92b62cd407b4bad92b60eac07b4bab92b6248c07b4ba992b6166407b4ba792b615040004ba592b6059c0004ba392b627540004ba192b619140004b9f85d60df43664b9d830e0baa5cdc9f705d52e6633282ea972f0a041754b9590020baa5c9c45505d52e46000808312b52e3e0008a7712b52e3600086dd12b52e2e000830312b52e262bb8000970f11a40004b85812600025c1ca8900012e06376800096ff1e140004b7d874200025bdc91d00012de600089a107b12dde000861107b12dd600088e907b12dce00089e507b12dc6000865507b12dbe000844d07b12db6000807507b12dae0008a6907b1) (q (ReplayFast.packedGroup 6 0x2dac4eb84e71ada140c4128b270c9e03ac52d810912cd3ba662184509dcb1ce42dc898710261f545638b470a163b9441c8e6d1cea1a2c339848f09e634441e284b706ed3b9e4c08be906293b966868d15091e0ddc69a84b706660f1420884f3094618b43394ee39be6337c1e387b906ae2b4446786131bd231ec63f8cc09aeb35a46ba87a315c2326435f4ee19816368c56582529dbf34cc4be81151ada140c4128b270c9e03ac52d810912cd3b767408ae09db720944b38b270212193c52d80ea9db3318c2a34ed78c52210416c4ed5854a3b4e593864f01d6296c768c10912cd3a467488b689d9f396422f84e305b201046058da3101a094a766ce5305f6272c6f6817c9d970f2c6f88e17037a0b9a764c3db1d6e0782763cad10f721aea762ca4b10893b0e6f9834f0e4e0f2c03f8cc31c2e00ac36b82e701021f2c45787fc9d83030c75fc3fd07a93af61f3816d13b1354670e89569acf2dd46a88d669d77376418888970889350e1db875b084e18a455f88410f46350a75ccc6718d635ba75bca4b04113a8664283671d6a3a8416e4eb5990a340c2718367118d3ace75088c69d6305444534eaf87a62da2756c8af15813aae7128463101a21d435d857900813aa610d898515a21fbc2c14ea78f823a961fe84789d47292c1f34ea1958222bc5af4e9f8b66176274ecc09116d3a6e1ad8e99915e08ca74bc233115e171a74ac7ef13b22b44525898507ce086c6ff86ba9d271cd4748c3d300293a3e1f6852700193a361738e8b8d763a265b483d316a935e66368c6b15c22dd45d88d670a8e35e42308d4313fa1e8c742875a9d0f01143ff841f05fa319c6358d6f03ba0a246c68503104a2c9c32780eb14b604244b34d7f97522eac35f8ae10f4635fa742cabf0c513a0e6b485a50a060772740cb01051135960ee8997038e359273fccdf19c6106c11b8a05023939f624783411a6a39ee19984109cf339b441c4e7785fa357666f8ce31ab939d615583330822128c31689b29ce7142c738c68b091d39be11e80bf1252264440f8b1b15b216e43398d8509e60f1425b843d0d0213e43cb883b028e0bf2736cb2f0f0534d669a81b49a6f34dc0574e6b926a35926b4c0cb1ad139a63ba8a189ccf029c54d4e658e0a0ca2731c8a109f93986301822a9cbf102c0194e5d967e1e7272dc3b3125d39662cf81c09caf28dc34e4e55857620fa729c4970189394655d87189c9f0d1c4604e4d8a420532725c421008d392657f87589c8f0dfc47c4e458ace0622721c9f90ccd390614288069c7f116c0434e3d821e25d271dc5e1042138e65a587ae9c6f0efc49f4e35948a1aba719c2cb10a538c62d38d449c5f072c6a24e2d94823512715c6a71a8938a61618d449c4f212c6a24e259a8a11cc3664e239a8a028c3664cc999923512710c5ff1a89387e1138d449c3b101c6a24e1b805e351270ccb3b1a89385e3cc8d449c2b0ec46a24e13925a3512708c59d1a89383e0df8d449c1b0c146a24e0b9a8a21fc6a34e099a8a137c6a34e079a8a042c6a34e059a8a25c46a34e039a8a177c6a34e019a8a083c6a34dff9a8a0fbc6a34dfd9a8a005c6a34dfb9a8a2d246a34df99a8a1eb46a34df79a8a0ef46a34df59a8a16b46a34df39a8a20b43664df19a8a11fc3664def94ea35126f6c6d91a8937ae1808d449bd31dd429a83d89bcf1f446a34de58856351a6f1c04f1a8d37865838d469bbf1d7c6a34ddd870e351a6edcd47006a0baa605cc0b1a8d37666a3879f05d5375e38d8d469bab230c6a34dd38a46351a6e8c14f1a8d373e4dd8d469b9b090c6a34dcb8846351a6e4cd450f62351a6e3cd450782351a6e2c9411a8d370e6a385af1a8937066a381cf1a8936fe6a38a471a8936f66a386b11a8936ee6a388551a8936e66a284ab1a8d36de6a380d91a8936d66a38acf1a8936ce6a3872d1a8936c66a385311a8936be6a38b111a8936b66a382bf05d536ae6a3884305d52f6e5ed8d469b53351c16a8d449b4f12e46a34da581ca351a6d1cadb1a8d368646b8d469b3f2aec38c80f09b3b1c5c2cd85fb103e0a7c4c881811252272c6cdc49100fd356e6ad81529b3322e417e4d9788a2123a6cac0151b270f4c2bf4d399a7234d459780390c1e0ccc1a082ab036a1e0c69e4d91912e351c6058c071a9135e61db8c6d18d6319c6ba884115c218a45ba8d670eb635e42a34d8d9aca35a42d28935157e032c3148b011a85363e4d987390b7236146728ce319be18b42518d8f1a6a2cbc69c8ce519c60aac0da8d810f060ddc69e84b706820f1430784f3058a05546c64d8f866600e420882c50682055460a8d5d8836357411b4d8d8aea08da6c2c98719c636126c5c2bb107e3334668898a9b130a4411b4d87930e361650282369b0334d45978c3d18720aac0da87831a75360e6b48bb7176a2ebc6c18bb5175e35d416c8c91192a360435f4d8395c2324c64c82d90d7e1e8c0654d819ade1e8c1448d7f957e35f63148b009af734cc4be8b2117722edc034844313ae151c5708887084e35e64fe84609aef2e141344d759ad20edc06588410f4618a435f8b0119360a246b74d738ce618b42518c1500721044162834102aa33842ba82369ae3291435782dc9adf2a046b78b6b16da275c2a3808909cd35be699897d022a221c04489d716e2151a6a5cd35165e0aac0da87831a81) (ReplayFast.packedGroup 6 0x344435f8967091e39ac36d8d350a060f3c199870b104a217c2088b2706ca21342a6806f097a1a1450f85c1065a0f2c43d8d7f1be2198c14481471ade28cc48c807f1dea387419e89df1fdb29947eb805e9e7b153479e89669fd724a42484fe9878a1edc25b8041087a093c50981809fcf3ddc7f14f1398162ef47894fe599ca361473a83409fc73f8c6ce841e9fc70bf46338edf0ffe36740224fe19a9e355c7ab8f9706ed3f7e2c0889c9eb33d6405f4f138ca615547894fdd90723f6e48d882e9fb330b461880049faf037c7eac16d07b53d9e38b859b0bf6027c3b8835f0b72251c56c80411636207c14f89910246060449482791e8e12447b34fd3896e10f27e8ce511e613b4e7698d649f9f0f4c39a4f979876344468a848f10723e5c4d94fcd91aa294c60a8d4d18763f242dc8ad906ee344468a848f107226cc48d87d51f9720bc563899f1275353610e8813052204746a64fc99f8a142c3d484a3182a355c7e3c62d13653f162c784810d16246c69e4fc399a2333466580bf1252264440f8b1b11aa16e44a38739008210f43408a1309f222740c0879704f23d1c15b8f67846601fc5688b291ecd3f066058bbd18561ab47dfcbf104a6197440785369f7b142c69dc4810d16246c69d4fbb9d4a105a7dcc2cd0e1d3bee6f98efa9f6f392c3f14fb598162ef431d844f1e253e5673a83411a1e3e544d94fb39cea0d044d98d0f1f2b18b47ca848e9f63213445b4faf823222da7d6c58103013eae15b879709f2160412781809f530cb43d14fa780fe160415b84f90f2d3cd668b8f3506813e963db87389f47160427c4fa1817e24a44c88c9f1942335c6888d15091e20e44d98e6d0d16142c3d484a30c5a355c2dc8739087a284c7a58181082e08cc1ab8ad1119e068c6f6809d18ee37a27cfc8af0fdd3e763cb8f509dab3b546b24f9b859a2b527ccccd71a2234547c9848f107226cc6ab8f979cda18b47cac68b0946142c3d44f659caa3d927c8c0bf1252264440f8b1b15b20f143db84b7008210f43408a1309f206043cb82b71f213e4e05f89291322207c58d88d50b72251c39c8041087a1a045098f4b09f20604119879715a20adc1ad8f9180fe0bec7c14f8f8faa204a7c6c4a30c593c8664f8ca11e420772768ced114b53e2e71289a49dab354476a83ca9aa337c46a84f7d9c9a01847be81189e3b34e43548f1c9f130ff418f4f87865a05bc7c2c06f0d093e0e4ef82549f0305bc7bfc06f143d351e71f8d469efb314c51f4f7b95a212b4287857f134a382c37f4f799caa04da7bbcad9163535166688ccd199631b463587170b3617ec04f8771175e16e47a98f2106ee0d7c56c89471636010440f829f132206044948f47092208cc03f8ad113be3d9a7a9c5b90e7210f434084f90f2e33446668ccb017e3d2c15b8929046601fc4c88ad1103e0d6c58d825511aa277c7a94d4788ba20246a3815b1a893dd672a82309ee7361421e85b90e713dc65a98f6f86323db60cb8f259e4a0b1469cc0391a72352c1994f6b9b96192a7b2cbe31eca13cc33989b31ae618b41998d370d5234d445b848f09da04647128d031ed326c473380b91c4e26942878ad10b8e38840794f6786b609527b2c0bf1252264440f8b1b15b20f143db84b7008210f434084f90f2e0adc03f89df00be234c1ad835715a203fc1198f311e9702fc4948f4b13213d8e340814709f23d863cb883a9ebf12641db832d1e7f3cfc3424f57817e24a44c8881f16362b641e287b7096e010421e8681142613e40c087971ead3d763cb843d1eb71a0427c4f59925216e44c88739103e10f458d86811426235427c8181128e1e5c0208f57856e10cc03f4f559b0e3d4e4a380409ea30adc03f4f4f882234dc05c4f4d95b21edc0204f4b8d02284c27c81810f2e3d1c15b82fb00fd3d262d9876e9e8f2bdc705874e9e8b32746bf8967065a1b6c2c283cf08923d0e42f88e09e832afc2d28503143e3cfe037896702de3cf643d8f3b8b8212f279ccba9193a1afc4b38e6b10f6140c2e08a1f1e6f12f40b7806e9e6b34442478d5f936634d46af862c9da73b4c1524f3399c2345c6a5837706662b6401c85b90d523c746c34f31991e334466b8d0903f13cbe08e8a529e5b2ea464e86bf12ce39ac08485031e57296c794c82501d6193c5934f27912216e2792c15513653c8e1fe83c69e432ea464e8f1f8d7e3c244b34efb81022c5c77d87fc9e3b18b44d94f1b99be0bf40ee86210ffe3b7a78bcf110bb6259a78ccc1b1a721aa460a88d514a63c6446a8a53043a306c69c86a9182a0a4478b89b29e3326cc11b8f1719b6204c08e841a9e2f18b43ea8d57109a16e43d48ad90a160ddc6888d151ddd3c566058bbd139e1fe4789c253150a2fc2788c6c31e1f2b9c1338f0d8ef611dc6b24f0b9642275a784ce6b0a062094593864f01d6296c08487ff047a188433184db10f60f3c2e0885f097a23840b7844900de06a43428aa1065a00dc3d18499157e054c3148d4313fa359c5708b0105123ae417e4f07830201fc50984911e0b26444944f03984a22da780cdd501713bfe2d981f09dfb3a6c58b4efb915e0d6a77cce990f713bde22288749deb397c6d581bd146201fc45b80b90f7a30846ef894a9de737c40f54ef199c608da777c48f107239b43454eed82da04ea775c967040621ec4a94edf9dbe))) (q (q (ReplayFast.packedGroup 6 0x13b472f8efaa01b010460b89b311b62b7c6ac8335055a10f43748a610d02367c44e900d04f1404633984f3078a3f0445d80bf1252264440f8b1b18162ebc11289930bfa232c1a787271c662df45bd8dab1fea40445d780bf1252264433984f31fea0f1440f8b1b1c6614447be8c8f175e02fc49489910ce613cc7fa83c501c6096c40f8b1b11aa335c68a8ffb0b723f0c4a38ff71f261ce417e8041087a07743408ff1113a39da647c37715b212dc2dc87b7087a36146c380410d02338427c889d0f2e09e415b891300fe26bc7c888d306b60d5c56888cf08f203fc18f82331e96323c72881f91caa1094453899b190233dc6f48afd08013df65d780bf1252264440f8b1b1efa2ebc05f8929132219cc2798ff51a2a35347fc8e6d1072311405f89291322207c58d8baf1aae16e439c8ad9087a0ddc3408cd71fee13e444e8e771f253df61bb8ad91aae16e2808cf151f6a3c4c5f88aab066a163c1398a8311b60024155848318820ccc5ab8c1720222ebc05f8929132219cc2798ff5078a038c12d881f16362354529821d0122344468b8ffb1ff2123c1a089b31f86251c148868b00a60bf4020823703ba142c1a68b47077603444558f7ca0230ddc56c84b70b7210f44c38d870d02284c4098ce109f222740c089b306821e5c13c87d508220adc563884d00fe2d1c4d7850b1f221a2c1ad848f15a238946818e2f0a1e269445b8e671ce13ff66058bbd175e2df45bf8b7b16da30ac3568ffd04a5403e4d7805e9dfb02fc49489911426060434084f90f2e0adc03f82fb122622dc80684ed1ca2397c77e8f4aa01b02fc49489911426060434084f90f2e0adc03f82fb122622dc27681191cbe399c58b88d306b61cd41ab8ad1095a03fc11982651e9601b42128f30a01734d441c83331a2640261a09007936640162088f8ca0073f447a550019c5a38946f984ed0232397c7338081134a09f41e983389fff2ef45d78b7f16f62db47708acb1ffb18ec29b8335055a27440288fb70ae139c621c81189ff7345c1a08d11091e34d419984111366335c5d780bf1252264433984f31fea0f14071825b130e36146c3881303ba0bf47fc87d50b1e2b1c42681ed168e1c2c7be80410f6e1ce421e868114263d2c27c889d030208cc3cb827915a20adc1ad807f05f6161c4d782549efb259c64e8ca1193e30647f8879710760adc0a3807f0cc6277c79c887b079617046f88ef5097a05bc0378685065a35fc1448d6f067a246402f8e1d1f7712c477f8a649fe3336466b8cd5034a0c9401684f90e02160413c818112263fc43318147146601fc17d89af1e8e3eec4534ff192ce327466c8cd51942327c79c887b0796170425e816f00de1a141968d7f051235bc05a88a71c3a37b423c835714221bfa7f7ce670c69353605f89291322207c58d88d51a9a294a7fac3c5103e2c6c669837715b212dc3db843d0082284c2f181809cef1e5c13c82b7135e01fa7fbccd919ae335405f89291322207c58d88d50b72251c39c8041087a1a047a5889d082e09e41ab891308f2086400f812c9f8302fc4948991103e2c6c5d782250bfa2df45bd8dab1f822f8c6158c291f6a3c4c19a8fcd11b6305a7e0cb59017e24a44c8881f16362ebc11285fd16fa2dec6d58fc11e4a2d6405f89291322207c58d8c0b177a2ebc5d48225132617f4465834f0e4e38cc5be8b7b1b562db45b58bdd15d212fc43082df0d8a0cd45558483055a18ec5a683c90dd224ac55a87a50d8e1cf42e982531dc2124c72c86ad149e3fdc60a8c2d186630ec6a78dc5078a371c7a98d571f2e07741bb84b7087a1a0450984f903021e5c15b807f1cee3c9417d8c151a9e0f145d78d571f2e0ddc25b843d0d0213e43cb883b1eca1edc02081470cc6277c7fa85751122106c6808d65182a106c7188efb00560f2c79e82a49feb35945d4823712ce21ec2e084bd0a9a2c9c41282a50a060f2c6b68e6b037a139c35f8b1713ae234c48c833d0ac60d5c44284e49fef2ebc5b78d9f18823fdc5d78f3506ee305c78e8d3916d63fd27fbcff703ba02fc4948991103e2c6c7b285b9130e2814409867309e61edc0208c17046e3fcc69c8ce1068219cc27983c501c6096c0d28325005a02fc4948991175e2dac7f783771cde12dc331843d0d02284c27c81810f2e0adc03f89df1fe2123c69a8333082221347be88b69f833f04789858f1f9a3e545be8225177a2dec6058dab0bfa2fc432e82ad0a6e094c72c8ee10e4e3fdc33984f3078a2df41128bbd16f6302c6d585fd17e21974156853704a639647708baf1f8202fc4948991103e2c6c7898fcd0b1e0d3c3938ffb1ff20ddc56c8e6f096e16e43db8663087a361c02086811426338427c818113660d043cb87d5056e2b1c03f8b4713be142c7f88e709ff7204c4c381dd0b723d927fccd111a2e123c1a089b30d161f547d0c50b1f332d1c5634f3d9e7a2c9a7a9c0bf1252264440f8b1b175e16e47a98ad906ee3e847cc4f63887a3d8a7fbc2fd1b0a3d4a7facf7d116d3fce3ea89b29ecb2ebc5d4873915b210f41bb8681193a13e435f89670f2e39ac41d8503028e20943318b2710f63cee79d854c9efb01842768f7d1cbe391c7b282389fe3359417d8e2f12ce21ec2e084bd0a9a2c9c15283cb037a2c5c1ad8ad104663b327f7cac7168e306434c88b9030a2ea464e8c9f1942) (ReplayFast.packedGroup 6 0x3b4c6318c650796387481383331a6e34d42478d0d1c4a340c41c89671e121afc2b18a9303462b442879015134a389c45b80b90d260462813cf6d18ca318c5d489671e121afc2b18a930afe12b413289b30c5a128c208834119ba106c37583c5096e10f450981231ed1407e02081dd1e4a2ebc79083771c663c5c79e845316b23a1c45d87170b3617ec80f8181053e2c6c56c8d4f0f6d3f962c78fe5008207745d78f2106ee38cc78b8f3d08a62d6474388bb0e2e407c2cd81810bf60a7c58d8ad90f6e3ecc33984f29fcb3f940ee8f3d16b222ec7d98f7c9fcb06040ee8baf1e420ddc78b8f3d08a62d6474388bb0e2e166c2fd829f16362b642dc8fe51f660bf433986210ffe39da812cf6720470bf4810c6210ffd3df678b84531d0e2ebc7908377201a0bf431087ff1efa3d9a80fcf1708a63a1c5d78f2106ee08f43318ba916de2dac80b901905fa18843ff8edf1da6318c63283cb1be238746f6901f066634d46a5848f1c4a38bc4b38f090d7e158c04e8a1103460d5c5688885094e03fc5ae8a79046638340be83731b5e01f472880d519ce07e42c6901ca03f37b46328c631752259c78486bf0ac602740d18ad10466406c1a08411094618b44d9501d8916139280dcd051a120dca80ccc6d1996334475c8ae11e8e0a241198b0115a218a40d18f41079637b470e86fea02f1c5c2cd85fb013e1dc41af89470ce63614279889105fa1edc20d862115b2340403e8e310ffe2c6c769881f07962644091892904f2124403f858700563bea7bdc7ef1ef6099280ace671f5d3da613c891302a22c8a758c7170b362ea46358c6d199633346678d8f087a284c4c88123125209e4248891300fe0954469896706ae3c2423c8eb10d7d3cf611e86631eb21ffc31082fd1d720a246c685031e7a2092805cf210ffe3b7c7698c6318ca0f2c7d98e1d1cda404c247900b188a37b470e8acb1cb22ea44b38f090d7e3f846828f68a0272b2c72c8ba91c5e259c7f08f090d7d3f866f686ff1422068c2bf835715a212b407f823304ca05f41b984651ca23cc43138b229a9b3c8473a8b59117635347f080449a9b19cc5d783770ffe35343ff8baf06ee3df47b381dc9a9b060473b81dc99031c5c14f85fb0b3539de27983c5096e10f4509899112523c5c76f8ed308a60f2c7438df11c3a1c5c248859b00fe17ec09189df053e09e458d813f15b216e4448841b1a021b5c01582551df62b5406f8e0b059a292c48483db013a3fc663a8a649f2738946818e2f134a3b3419c8ff787a6185a7e1ce1d19861bfc4ab8ffb9212323e29380029d2f3a5c7664f699a32196c1ab8a110dfd3d9e2dc8ad91636207c4c889291e2e3b7c769845307963a1c38b84911c3a37b42cd807f0246277c17d8279027e3d9c12a8e5111a62b541ab82cd01fe24247988afd01393df6339889108363b4c03e8e31079638746f6817d04662b440d186fe9ceb3c344ed80eb14b6082c2298e871eb21ffc7f0c62105fa0774806cd851a893d6678689db01d6296c08489669f83302c5de822516fa2dfc5bd8fc11cae3d64729885104a618ec0af83350906236c17785cf16ca30c46f38c169eb33f0472b80bf1252264440f8b1b175e08944c985fd0e4e2df45bd8dab1eb22f8c6158a851e2a3ed47898aab066a163c7e684fb001231046298efd1f660ddc33984f31ead3d667928fc1175e1c9c7fe86ad15963d648068c151fc140367e08ffd15961ab47b88f6f0e4e2ebc77e837705a6096c05f892913224034393824f0302160427c8797056e233403f500d8082008c25b843d0d02284c27c81810f2e0adc4e5807e9ea31e5c2998f5098a739743cd8c5304513bf605f892913223cd433984f3078a038c12d901100821edc39c843d0d02284c27c81810f2e0adc4e5807e9ea721d40dc8444a0233eac466807e9f5b0694192802d107628cc3cb807f09f210cc7d64fc196fa08945de8b7b18163f0442882530ca602fc4948991103e2c6c5d78ffd185230ac7e68b7d177a2dec60582530c760cd446d8c169ffb2df41128bbd16f6302c1298537055a014432e863b066a274425f8baf132617f45bf8dab16da2fc42b88bdd15d2392c45d87e29f833c947e088bb017e24a44c8881f1636302c5de8baf044a264c2fe88cb0e4e2df45bd8dab1ffa404460a8c2d186630ec7e68f191a9e194c1b789591e260f141298ee11b8a2f8c2888e591b8e3d4c6ab8f9706ee2b6425b87b7087a0104340889d1dfa09e2808c2250bfa2df45bd8dab20222f8c6148fb5066a236c60b50119ede3c947e088bb017e24a44c8881f1636302c5de8baf044a264c2fe872716fa2dec6d58fff20223cd41bb8ad91f66163c3298f1304a6144472c900d1cea3ecc2c789591e3a3df467089b3068218b42518411066634dc69a848f1c4a340c45b84ed0232397c7b44f7d9e4a02fc4948baf1e6a0ddc7d9858f12b23c7439382370aea13cc1e284b7087a1a0444e8efd04f139d602080230f6e12dc279843d0aea1a04509823709f222740c0879704f226cc15b8d7300fe0ccc17d8587135e34d412a848f06b638bc56882331d9940365d78f3506ee3c7405f892916de14448068f6f1eda02fc4948991103e2c6c56c8f1d00461edc25b86eb087a106c3408a1319ba340427c889d03020d043cb827900fa38c473a82b70b1e01fc45b89590b0e)) (q (ReplayFast.packedGroup 6 0x3c547da8f1315560cd42c784fb00123e546208c531ced40067b68fc102ba093c79e8b59117608944c985fd16fa2dfc5bd8dab1ffa3ffc72c8e771e3a3e542c781ed1e26144402087b709e61bac8008c19136635cc69b80b91bbe252c4d888b6a0033e542c789591e3a106c66e8d0100fa26cc1a0862d094610441998d35091e400445b4e778ce613cc3db824f00813f966408baf1f82302c5de82250bfa232c3938b7d16f636ac7f28c2d186639dc5f18a851e26094c7e68fc502be2c6c2858483103e1ea41f88991094637144948dc71efa077478b8f3d08a62d6474388bb0e2e12442cd807f0bf6048c13c829f03022ebc79083771e2e114c74387170b3617ec04f877106be294c2c382fb1cfe0bf431087ff1dbe04fc12a8ad51bda0b3448486fe9cef3f947fe8acb1cee3ff40ee8f250e4e0d3c4658fc11fca39645658e75182a353c6198c31185a306c5d78f2106ee302c5be8dab1e2e3cf42298b591d0e22ec38b859b0bf6027c3b8835f20523c945658e59186630b460a8c0b11960d3c3938b7d1b5640948098f25069e3d041e58df11e2e2b2c72c8c33185a30546058ba911962df46d5858f1cda0dbc69e8dc51a6a371c4d989670c5a128c3d4870b1e36106c4488575046e338c17e86210ffe09fc76f8c6318ca246478486bf1bda3f847e18e2b1e0221d2809cfc906de26cc6e2862d1b8e128c3d4850b0d16123c4b38f1b083622442ba823719c60bf431087ff1dbe318c6329012a05301043db894715b23f2458d836f103e37144c881231b8e24a413c849100fe0bec2c38d5d05fa18843ff8edf18ca04fc12a88d306b62b546f6835715a20b3407f8233121240a273bc18103ba3c945d78fc11e420ddc60a8d4f078a12dc21e8a13132224a46198c2d1816232c1a7872716fa36ac78b8f3d1e82114c5ac83cb1d0e22ec6f887170922166c03f85fb02460a7c13c8b1b0b0e2b647e685b90f6e0dbc6ae80411b8a0bf46e386210ffe3b7c73b813f0aea409c11b4d3b8b1e34ea640cc2b0d5a3ff27bec62d13653f767ee899e9cff305473f4d5d9e4a30546ae50259e2e114c7438baf1e420ddc6a290249e372b2c72c8ba91e3638c46318c651e123f8435f4e75982a2ebc79083771aae39d42dc8b5915b222ec58d81dd1e2e3df4229818119023a1a7becbaf1e420ddc78b8f7d08a6010480b8e869fcb08942fe8b7d16f636ac7f28be318523ed419a88db182d3f960ee8f6f1e4a3f9460c8ffd159639645d78fc11e420ddc465834f0e4e38cc78b8f3d08a62d6474388bb0e2e166c2fd900d1ece403478b84531d0e1c5c2cd8fc11e7a2d6445d8fe518323ff45658e59175e3c841bb8ba9044a264c2fe88cb069e1c9c7198b7d16f636ac7588fc11cb208f433188cb069e2dbc80c82fd0c42402a758c1811d620bf431087ff04fe3ecc76f8ed30b1e318c63283cb1e26387430a85111a9a352c4d98967066635cc78484f30d7e0f142b184b7152610f42bf8a13095a048c1328f689a9b38746f88fb30b1e25645788c6518c639b478e8c0b17520d046a683331a6e34d42478d0d1c4a340c80a883912ce3c2435f8563152628440d1835715a22d742878ce7134a24647058e271f863fb26a6c411094618b44d94f678082008c25b843d1ece3c8411e866317522dbc5b5901905fa18843ff8edf1da6318c63283cb1c3a37b46a6901b12ce08cc7848ad10d7e068c2b1809c9a9b37b470e8c6518c62ea41a08d4d066634d42478e2f12ce3c2435f8563013a28440d1835715a2221407f8b5d0466339c1b989191ca240740fc4d4d8822128c31689b29ecf060414f8a13163626440918ad9125209e43db849109e601fc2ba8587046e338c4d782fd0c421ffc76f8ed3079637c470e90269af32b1c5a383409e8308f433184db079e217c47084490b0a3b4c7a0832d0ffe18a431082fd1d723a046bc50299e8e027457e81f89f773eec58b4fed9ea602e2806cbaf1f823c841bb8f1708a63a1c38b859b0bf6027c3b8835f1e7a2d6445d8ffd159639641a787270ce6403427982fd0c421ffc76f8ed3079637c470e8fed1f821c9c7fe8e5915963c5c2298e87201a0bf431087ff069e3b4c1e58e1d1be23b7c5d78f2106ee19cc27983c5096e10f438b859b0bf63cf45ac88bb2052232c7e087271ffa39645658f1708a63a1c80682fd0c421ffc1a78ed3079638746f88edf18ca318c13f8f3d16b222ec7f28c19175e3c841bb8c0b044a17f45be8b7f16f636ac6f690131ece123c4c38d871a6a204c670891913660d047e187d510ea2b1c5a3850b0e161a2c2c78af103da3c4c30a84450c96399c6dd8dd5129602e472f8e2b1a9a2992814c18114260a7c4c88123163624a413c8ad90922244c2dc807f1b0e04fc8134fed8082251c3db8d8715b2246458d881f1322048c4948279092202d403f8587037a3fb2813c1bd00be24647dd4d4d81e6407e00185270f913f967fe8acb1cb23f04465834f0e4e3f947fe8acb1cb23f0411289930bfa232c1a7872716fa2dec6d589591e26407c5658e591a9a409c0ee8e591596353411e866316de402c31082fd18d631b46728eb915c226cc1a082890c5a2c04251862908223d0419983cb1a6a3874809848ea04f06040ee8f1d175e3c841bb8ba91c663c5c2298e870e2e166c7d98e6d1e7a2d6445d85111d620bf431087ff1dbe) (ReplayFast.packedGroup 6 0x2854097903504f2259c78490429fd338d45cc8bbd14463b847d9ca15139e197c58e5043a0861afa7e1c8cb03ba0d3c7a083cb1c3a37c478b90310ffe3b7c81e903f1b462e646408f5916b22fec6a6872716fe38d46058bbd175221d46618fc3130e3ecc61b86ad201a094c50289cf02be2aac2418b1d05de285451189671e121afc2b18fe912120b340018957123208da7d9cfc3130e0d3c0ee8f4107963c5c81888751986232c70e8df10ffe3b7c81e903f1b462e646408f5916b22fec6a6858f0e4e2dfc6058bbd17523f247d98a0512ce3c2435f85632092288c10b825302be120c1778fe912120b340018957123208da824c1dd1e2e40c443a88cb175240f481f8da3173232043ff8f5916b22fec6a6858f1f863f244b38f090d7e3b7c2b18fb30ce613cc1a78f410796330c70e8df108a62ebc79083770e4e38d46058bbd142a2c7455589cf04a63b844288fe715262424166800312ae24646c34fe98ce622442798f4107963c5c70e8453175e3c841bb8da315260a7472b8fe71bda2d946f3841b19b6361a7f3ce871fd23f9a7e1c34f03ba3d041e58f17206221d45d78f2106ee114c74387170b3617ec04f877106be232c70e87ff1dbe40f481f8f5916b22fec64087271c6a2e645d485b9128e2b6458d881f1322048c494849100fe3f0c4e78aab163a2854727812f144609e481a804120861afc78489669f873c5c2298e87175e3c841bb85b915b22c6c40f89911252124403f87170b3617ec14f8f41079638746f88b991b46302c5de82531dc221447f181811bda0bec37f8fc3121231e41668ad51f05411e5aa84ad208b15fc5b48a9318ea255a821c8cd0ac6208c0a88a93142224241ab82cd08f22b5445385e704a9402e71a8c0b177a15241b18aab055a273c21f900a9f071c5c2cd85fb013e1dc41af85b9128e2b640208b1b103e2644494849100fe23347c150419cb221448204d899b120872820cf1708a63a1c5d78f2106ee16e47f38d449f7f163c7df503d98c631ac81e503f98ca31b481ed0231dbd40ee28584811f7f1a2c48d8d3ea07326cc6728ce3043a1ea4251862d207135864668a929e2b38d45cc8da318162ef46d58b6d1e2a358425f83350ee618ec8054f159c6a302c5de8f1515562c7450a82170bd63efa81cce7f06822d1c11b8ac7206f1f5414850358e2e166c4c88123125209e4248813f00fd40ce40f8122a06308f44fa827f1dbe188463382fc9ed73dac43a502f89221cbc03f502d9aae16e2815c3350012310280ec9870b713da610187551ed13dae2068f6a9ed322f41014d4d9c6a302c5de87f70ca6402e50a821704a5406632982529d63332472189489ecf332c66687dea01b3504251862d1365405e39c84b70b720ddc4c38fa11025409e72983dc9e031b5c77d4f1b982a353c1e28739096e16e41bb8f971aad34f67298b64a027163c6a088d514a60874048884d2026344468b848f068226cc34580530a1640a2809c37715b216e4812c9871fe6204a814cb4701a139d660b8c410e7a19440fd4f7d8b6607fa73bc56510e93fb66c285b89d7f19cc27987b7128e1ce46c28f639ec60bf27a9ce6310553b1e48990158d02227413c50079a6e1c2c6a5900706813e367c689b29deb160c75e86ba9d87259c43d85c09fff02e42478d350e153f1e3d484a31f8d3bee71487951df53c4e4018e0c9f6b0cf402f4fa19a2a345c41c83411366246c3ea84811f41366e28588391e4b246c2404d418b1e0aac19987a90822142c1a084810d16246c6a0500989e63db4339841b19ba40227fecf950ce613cc1e28739096e16e41bb89871ff2204a640cda3044a2ef45cc8c0b19022144129863b066a236c7fe8c2916fe057c24182ef182e3f667298fd89e23176c7884f0f83c63c3a786c9db1e193dbe7b780229a7334e43544d65854a35926a7cf251a9d3dc67b882d29edb3db437550019e4a15d27e0c341116e10444264fe58e6a0f4c1324c8199023f947e082250e4e2dec8008d9b03b940060ee8fe51cae2ebc7e08f2106ee08944c985fd0e4e2df45bd8dab1e2e114c7438fe316362b648008be3150a3c547da8f1315560cd42c784fb00123e54620867318a613cc7f450019eda3c947b78baf1f823c841bb872711963f9478b84531fc62c6c56c8e870e2e166c1a78f41079638746f88f3d16b222ec800818118162ea411289930bfa38cc5be8b7b1b562dac7fe8fff1cb23fa427986eb0ce615d478e8f950b1e39b457881ed12b23c4c30a85111d86306411b8ce313660bf46b98621066634dc3ff827f1a6a3b7c2478c6318ca24646868d031072259c78486bf0ac63bd47128e1d06aa405476380b91c163d4c14e8e4319860e4c75186ba9deb010401184b7087a284c4c88123125209e424880b51dea13945328ebf11093b0e7b78f950b1e25645788e6d1e3a0d3c1e587270836337466f8d0113660d0417e862d0c42128c13f8411066634dc69a848f1a1a38b441c8ec70082008c25b843d14262644494849100fe3b0c3978fec9b373c9460a8d4f175e3c841bb8bbd1e2e114c7438fe316362b647e68fe90ca63b82763ce251c3a0d5480a80b9134a3d4c2878e4319863b1a7f4c7b71fd201044c888cd1252366a800c1dd1fca395c5d78fc11e420ddc11289930bfa1c9c5be8b7b1b563c5c2298fe316362b648008be3150a)))) (q (q (q (ReplayFast.packedGroup 6 0x30dc41c83411cda40fe20882ab06653e5e2dc8739087a1a0427c8797056e01fc05f8baf1252264440f8b1b15b20ddc66a8cd316d212b413287cb15a208cc7a08e5d119a277c5914f359f2e3cd27a0cda3177a2e6460582531cb202fc4948991103e2c6c46a8baf0b72251c39c8ad9008210f41bb83510d02284c66b818109f21e5c15b807f206b272c7a54f2191960d3c3938b7f175e2ea47908377206a118c54a8bc7101a02840ee8f171e8240fc81e845320620f2c74388751c3a330c38b859b0bf6027c3b8835f14a63dac31082fd18ce332c6668ce319ca40e44d98f831aba36141a0862d12ce128c78484110d7e0ccc1558d351cda35040ee8f17206221d47a083cb198638746f88453175e3c841bb8da305d23cf461a883912163ac41e38b5506ae12b42a9857f16d2255c71d844b205e23d4549829d1cae3d3279ec95905d23c740ee8f17206221d46648f410796330c70e8df11e7a2d642478d0d1072412435d83c716aa0d5c25685530afe2da44ab8e3b089640bc47a8fe315253e0e5d783770e2e166c2fd809f0ee20d7c2318875199220344a38f8311a61cd41ab84ad0cb62d5435d89491d56410a7b5c727069e232c5d78f2106ee40d4231880d03ba40fc81e8f4107963c5c2298e87206221d43ff8edf1ed6330c70e8df117523f2461a8c37209630ac393834f119640d4231880d03ba40fc81e8f4107963c5c81888751dbe330c70e8df101422f1c54a8b7f05d225643e68f691e3a411c6158f17206221d47a083cb198638746f88453175e3c841bb8da31cae3f9c5aa84ad0afe2da44ab891918ea40bc7a6829c9fcf30dc61a8f17206221d46648453175e3c841bb8c0b0d7625247338d271dd220e46f28de31cda3f9c15583332011411e8238cc9198638746f88ba90d76399c4b38f090d7e158c5498909116e0b342f480031cbe0b9a7b4c727069e232c5d78f2106ee40d4231880d03ba40fc81e8f4107963c5c2298e87206221d476f8f6b198638746f88bc716fe3da44ab89191b0d412e80689671f323c2428586bf0902246c41c890b1d622d542568b6912ae24646c34fc98e4e0d3c4658baf1e420ddc81a8463101a077481f903d1e820f2c78b84531d0e40c443a87ff1dbe3dac6618e1d178e2dfc6d18ba91f921c9c1a788cb206a118c40681dd1e820f2c78b903110ea1ffc76f8cc9198638746f88f3d16b202845e38a9519022dfc47382e912b2412c78e8fc7209a1ffc76f8f17206221d46648453207a40fc5d78f2106ee368c5de83d516d2000c1ab84ad059a216c5aa89090d7625246938ca30ac62a4c8278c151fb2353c7f3504f9cce3c747ca8e6d1ce220e2826c2e712ae397c71d891918ea40bc7f18a930afe12b45aa86bb1292399c72083ff17c617a445b504b8e4e0d3c4658baf1e420ddc81a8463101a077481f903d1e820f2c78b84531d0e40c443a8edf1ed6330c70e8df1178e2dfc7b489571232361a7e4c58f1f923e544b386731e12042427986bf1e1e158c7cc904b16d2000c25682cd16aa24245498e571fce394c66486bb12924134733858f0556142c3858d3b0d16123c33b80b91b9e2b0c6f08b650efe21b432f87f2a09b1a0c101504b9be2255c48c8d86a093399c73850439a4e34627a6cfe71bda3f827ccc987140a204c11b8ce113660d047cc87d49fc73c5c2298baf1e420ddc6d18e571fce394c8208fe306aa3d3458d502f89e6400411b4e71916e30947384fe39cae3c5c2298e871b46207c7f18991208224a48174f698ce613cc1748edf1e2e114c81e903f175e3c841bb8da3177a0f540018357059a216c4848ca30ac62a4c14e8e571fce37b45b28de71aad3dae5d48f6b0e2e166c2fd809f0ee20d7c4a380410b722b6458d881f132224a4248807f13be23346648cc31c3a37c42b18d610afe242425682cd16aa09940018ad51292255c6598c7916460e147c14f6b8d7e3c244b34ff39f8e26cc31684a320820ba47e48d40a0833f645b290071f87378405c5035975e3c841bb8c810e4e38d45cc8da318162ef481a80450c421c5c17e859b19c617ec0ee809f1e7a1dc45ac835f17f6294c6a68fe91b1240e44d9850b0faa3f146a084a3109a18b46c28fc3208207727e1c253139e2aac58e8a15035e22da81acc811c6a2e646d18c0b177a1ffc7ac8b5917f6353481a898710263f0c61b86ad1a82094c4e78aab163a28540d788b7109a3fca7e1d03518161ffc7ac8b5917f6368c5cc8c812016077478b90311f86390c7b5834f1e820f2c76f8d4d177a2ebc5b58fc912ce0424787820303663da410b82530c760cd438385f3001231040938ef718a226641d34f698ffe077476f834f1e820f2c6058f5916b22fec6d18b991902402c78b90311f86390c7b58d4d206a3f244b381091e1e080c0d98baf1c6a2dac50a8773066a1c1c2f980091882049c77b8c5113320e9a7f0cde516c940d639381dd1e2e114c7438baf1e420ddc2dc8ad91636207c4c88929092201fc38b859b0bf6027c3b8835f128e32043ff8f5916b22fec7f4804113be048c14f8fc311960d3c7a083cb1c3a40c476f903d207e368c5cc900b1c6a2ea481a89df119a302c7218f6b1c3a3b7c5de8ba9163a2aac4e782531cb221440c08ded12ce3c2408486bf1e1e158c7f08203013a37e40d98a110afe0d5c25680c304ca3da46598b22a06b) (ReplayFast.packedGroup 6 0x40047784f1999c2361a799c84d08223ccc1a08c3b1e313fa65d78377069e3c5c1e58d65164e3c8405f89291322207c58d8c811fd22e645de86531dc13fa68068e6f0cc63fa45fd8f3b92ce21ec79d8b589ff312f42a64fb38a0639ac35f4d459b262d5278bcf3d130e204c0ee8f21017e24a44c8881f163632041a787271732368c6058bbd175e2ea478b8c9d193e32846698cd7207a1afc4b386731b0a39ac27982fd0a060f1441280e3164e096c0d28325005a3e843298d4504a63ecc05f903d0ce613cc1e280e304b63fe403f82b70f2e13e4340843d0e721edc02088511f553ece7d9807f1466051c331887b0b8212f42a68d4d17f62d6278bcf3d1e4202fc4948991103e2c6c64088cb069e1c9c5cc8da3175e3c5c7bd8f1d201a353460488b69f6719cc2798d85198637c480c82e707aa1f2c1ed835715a2292c467823301be37a47d9885113be3d2c0208fa508793ece7da8d869ff324a44c8903d0ce613cc4e588cd00821edc39c843d142621440c04fa18b1e3f347d08c351ff135165cc8bbd0ca63b82806cfcd20193d9601586d7162d403e0de900e9a9f30546a7500b9ae64022743c7cb15a21ff41ea83570cb637c420d8cdd0056340436b8d191c5a02027bdc0bf1252264440f8b1b175e0ddc56c8cc31be2390c664867309e60f143db84b7008210f43408a1309f21e5c15b807f1ef6261c5028cc31be2302c5de865304a621440c09031121208dc16681bd00060b9a7bdc58f1f9a3e6428584810d16246c80c82e716d212b45aa86bb08d615e469f4ef59c8633242bc84e31de940660de8d869e2f3cf478b8baf1e4202fc4948991103e2c6c7e68d41130e204c80c8c0913661f5442688b6a03332047f44f418ca20bba78bcb99177a194c7704f3d83ba3c8405f89291322207c58d88d514a6232c1a78727175e16e439c8ad9087a0ddc3408d111a2a3cb427c879710763d141e5903d1e7a3c5c72e8f410c76273c32983351556163c7e680090a92406461a883912361204285903905fa051c4fa8875180a3dea7a0ce5d0b721ce421e868109f21e5c15b807f017e24a44c88a131732368c6058bbd04a63d041a8823303022b440d190309e2f1c9c79085b90e7210f434084f90f2e0adc03f883b017e2ebc4948991103e2c6c56c837719a623544a381dd1e2e114c7438a531732368c6058bbd008223348058c35186e3d940a382fd19c635146c44f65975e3c8405f89291322207c58d85b915b20ddc68b900b186e0d0468a8c3510721ce421e868109f21e5c46a834f03ba20ec7a283cb207a3cf4529821d012226cc0298f2d190238d45cc8da318162ef44fa8875180a3d9448d84810a162d1c06888b70d5a06bc7d98252a0173c842dc8739087a1a0427c8797017e24a44c8881f163623541a781dd175e2b641bb883b1e8a0f2c81e8f3d136e259c64f8c9d14a632045cc8da32016051c17e8ce31d7239fc6c482891ff235fc2c7832d0d0a01bc0b784bd0b8221ec2b28875180a3532805cbaf1e4202fc4948991103e2c6c2dc8ad906ee34442478739087a1a0427c879711aa0d3c0ee883b1e8a0f2c81e8f3d14a6087404889b300a60d347968d171a2a32045cc8da3181627d443a8c051e2a3d947e6901306820eec4cf882f123620e409388b71242402c77b4fb5837a3ed27b2c875180a353280ccf21017e24a44c8881f163623545298c8118162ebc2478c410d16142c81c82fd028e27d443a8c0507523c540938ef6a07b26cc68b862d207a128a7a2c9b7030a327c79c8f450cc60a240a38eb905f93cf63938f210b721ce421e868109f21e5c15b807f1e7a233472e80bf175e24a44c8881f16362b641bb8cd303ba3c5c2298e8711aa294c5cc8da318162ef480c87271e4216e439c843d0d0213e43cb82b700fe233472e883b175e02fc4948991103e2c6c56c837719aa334c0ee88d514a632041a78e3517323d940a386631e722d645fd8fc91f2e3f3461a8fa11d953e5e5d78f21017e24a44c8881f163616e456c837703ba3ce43938739087a1a0427c8797056e01fc4668e5d19aa334c46a8a5319020d3c71a8b991f92163c7e68ff91d95406617e8ce31cfe362480c8c351a8940665d78f21017e24a44c8881f163616e456c837713661f5468b83411a2232045cc8da3091e3fe469a858f0666104442688b71812353279ec5b9175e3c8405f89291322207c58d8ad906ee23544a38a531732368c6058bbd00823cf479080bf1252264440f8b1b0b7207747b28f7b17f62d6279ec2fd19c639fc6c48f3d186a035c80c8fa09a8b3e84329825305923512765cecb16d23e5c25689cf04ca2aac5918b1d20953b2e6618ecb1b11412e7278a149f9332045cc8da31a993cf65d78f21017e24a44c8881f16362b641bb8ff91e7a163a7e6cc371f993dee79080bf1252264440f8b1b11aa251c0208c811fd13e0625e8f8107953b3e6648041119615e47678f7b208701042bc8ecf0b053cd65d789b30c5a128c81e8377096e10f434084f90f2e20ec0a389f508c621d479a8eb10cb632ac1ab8a1115253f8e2bc8582a0930ff4061503d9a2a40f27a6c78f01713cd6406804108c62ebc79a8377096e10f434084f90f2e20ec0a389f51d5621d468c8cc908d61aea79ec65317322ef47704f839bca3dae2af800509862d92818cded13961bfa81ecf35186a)) (q (ReplayFast.packedGroup 6 0x158c549857f121212b4166826500062b547da8f971cbe40bc2f484ed078a399c3f084b7121e10f4765504b93be37c45d78f21017e24a44c8881f16362dac393834f119607746a68a9501423c54806895912ce3c7440684631752412c0ee8f21017e24a44c8881f16362ebc5b58727069e232c6a68a9501423c5480689590aaa3f1c78e880d08c633244ef850b1732302c6d58b6d119a3bd42478d350d161c2c7368d3b1f9a1aec6938e670eca20e405c88b71ce2404a825c87513ea3b7c0848a5b01d623343278b27104a140c73586bf0ac62a4c2bf8909095a0b34132800315aa0b9c4ab8e5f18f222dc12a8c251e753a1e02087b709e63db46a790071abe3e5473688391d0e330c78188b710ea27d47ac8edf02122d6452d8e71087203ac62a83a709da412c3278e3b1cbe2c9c53288250006140c1668e6b12123da435f4e87a00237c478e8e87046e06f44d982e71ae60f545b4800306660d5c25682cd1a6a216c5aa8909091e411c66486bb0cee399c05c88b7136230842f4504790ea27d476f8c6318ca328c2b1904b1525410e1e58d651da6287c59389f50a06153443a85a51ada39ac664904b1ad2139c35f89d70ac62d645498a110afe0e4c1ab84ad149622145aa826516ce22dc61290430f6e13cc6a79001200e357c7ca8e6d107239c421c8e670d2631541d384ed03b602e471d8e5f195e13142728cf9046d410e664804113be3c5c821848f0d1639b441c8fc91ddf076c659890e9d57118c43a8cc90d7625246938eab1f923bba7b4c56315253a1e6f88e87083600ac173504b9f8e395c4e5872f20823f4a765c15120293e5e6f88a6518f2017a79dc3850bd2399c2c14fc99cce39c269dc9df1be21ee45aa83e715a212b4525861316d227641738e5f116e30945f885e917ba399c2c1804d08523302809cc3b184a2fc42f48bdd15d226c40f28c170b2212ea78ac663017e24a44c8881f16362ebc1bb8ad90b72203423186731e3213cc1e287b7096e010421e868109f21e5c15b807f1dc20f2c76989f510ea23344ef8fe39752259c43d85c1097a05bc0378a1f0a0635b473584e70d7e275c2b18a93142215fc1ab84ad0cb62d541328f171a32138c7f14f17999211ac48581da9dc3203402090191be2118c77088cd13be40641ea8b6900060f6c1ab84ad059a292c0e182651212037c5498b1700be361c1c28517201e160c5918e5b195a28e40644ee185ce2994661887513ea3b7c48c8d869e7b06a45504fcd9c8633244a44d4d9a9a3c843938fcd00fe0adc3cb84f90d0210f479e903d1b1e0bf45d783771ee2096c0d28325005a28cc0a38f171dc1353679e8f21175e368c5cc80bf1252264440f8b1b201a32046a64f3d9e421c9c7e6807f056e1e5c27c8681087a3c5c79e89871026077405f89291322207c58d8c811732368c5d786731b0a13cc17e83c501c612dc12d8377034a3cb47d08325005a28cc0a389f510ea30146a64fcd9e7a3f3481e8d8505fa19cc27983c501c6096c0d28325005a1a6445c81dd1752327435f8e6b0a06209459389671e2e3c545fd8c0510ea159443d85c1097a15345ac4f15975e3c8405f89291322207c58d8f3d1f9a261c4098da317323e846408d4c9ebb0f4c4aa4fcd9f9a3c747ae8c09116d3d766d18b99175e3c8405f89291322207c58d8fcd201a32046a64d9986ee3dc412d81a5064a00b434c89b71b3220ec6c78f5c9abf3434689848f1abe0d027e6cbaf06ee39bc7e68e591e7a3bdc7cc850b1e4202fc4948991175e0ddc33984f3078a12dc21e8a13103e2c6c7378f17190238d45cc8da30d5a214410b81811dc23c546a68a150b1e404c69d87e90d16289c247828d1f26399c7384fcd9e7a409477b8da3177a2e6460582530ca6350442689cf15562c7478b8c811c6a3f3450a8bfb180a2d6443a89f51eb13e465b68fb69f9b06bc45b4fe9887e3a7640783629dc32fec602887513ea3d645ac4ef7982a355a78bcf3d130e204c0ee8f21017e24a44c8881f1636235464088cb069e1c9c71a8b991b46302c5de8baf1e2e0f2c77b8cd319aa344481e8fa11e723d1433990250fee194c331883b09e6094c75f8797078a13e4071825b034a1604192802d146601fc7708041119a1ab4428848f030234d481883330afe3ccc25682651646393c74e8a149def0d3c78b83cb1aca2c9c79080bf1252264440f8b1b19021c9c5cc8da3175e0ddc7b8825b034a0c940168ef71e4202fc4948991103e2c6c5d78fe91e3a40346d18b991902353460488b69fd33fa479080bf1252264440f8b1b175e0ddc33984f31cde198c79e9025069e3c5c1e58d65164e320446587271c6a2e646d18c0b177a3f3405f89291322207c58d8ad90f6e01044ef83c5096e10f450988cd1cb221440c082fb206228440d1857f12120d5c56884ad059a03fc119826515aa3d1c5918f911ca220cc7984fcd84a6273c3298aab1f9a350458e884d1f922fec79d4fc9942a06bc45b4ef780fe0adc519879709f21a0421e84b71b1e0f1417e84f3028e19cc331900d12ce21ec2e084bd0a9a2d645fd8d4c9dc32ef45cc8ee09fa7272c46681810082284c7b78fd29cff0bec8188b171f4b3e6c4844f7b9366123c69a83330822357417e814710761e5c27c8681087a12dc78d83c5201613ca6aecce51aba0d027d5cf6f0f6e12dc7b18ef189e6) (ReplayFast.packedGroup 6 0x1bc342832d1afe0a246b79045095a2d5435d8e67116e3ebc21c8b589f5f22dc7d78c211aad3c566a680a1101a2f1c54a84631e4202fc4948991103e2c6c465834f0e4e2dfc6d18baf06ee3dc456c825b0b720694192802d1e2a39bc7d58d99201a010426389591a7601fc7ab901310ea15947d38e6f12ce21ec2e084bd02de01bc5d789b30c5a128c7bd8fc71ee2096c0ee8b991b462ea45b584e313be3fcc4ef8cbb197232d46878e6f1e3a3c0c2b88e4b200e12b45b4873507d64102803ce6f1e3a22dc27189b3019a099446385831996399c14a82fd0bd2051c41d879709f21a0421e8f1b1ab2401c4d880b89fe70f2c50f85031ada39ac6c684e70d7e0a244eb8eb90ac60bf45498147034615fc41d8ad1095a1e5c119826509f2160c59186810b020a5468d8627087a190c766855f1e3606048038ff29f4f3c8405f89291322207c58d8baf06ee2b642dc8f151cde259c4d98d991a9a118c80988750aca21ec2e084bd02de01bc6d18b7f0e4e2f1c4068f7104b60694192802d1a7601fc7ab862d09463dec80689590aaa3eac0208f1d01422a540ee834f1732302c6d58fa707963b4c50f85031e6941166f890449d9f3cb433189f51e7221d466183ca9f87345c66a8cd30cc63e8479c83ca9f4337c44ef8b231def111c1328357095a2d745b4873520813afe81e867309e6259c64e8f2d1942327c05f89291322207c58d88d5175e251c3db8ebf130e3bdc39c866313ea204c7cc843d1e7221ec43a8fa10e161a0450983cb0b820ba427c8df1198612f43cb816f056e01bc03f868520320cb41738d7f00060f6c14482cd149635bc48480df206206047e18a9318ee017c4f784369f87395c3978fc316c941067b2904ba09629947b3805f19fa339a7d3c9df1a06138c7128d0f1be222dc6128bf117ba3e9c2568b690e6a0fac1738f65209706f48254fa7984a37c44ef89a304ca33042c18b051cce17a472f82e71fae2c5a79ac7271e422ebc1bb8f7104b60694192802d1e2a34ec03f8d4d101a02fc4948991103e2c6c56c8fab0082277c2dc8e6f136618b42518f7b09c6368c5bf8bc71eae343c7e388cb17522dac6b68e6b1b1a139c35f828913ae158c75c8a9305fa068c2bf814715a212b441d823316aa09943cb8f350b062c8c27c83c5052a346c31386810b02353c76686430302401c2af8ff39fe6164c05c50138e4e3c845d783771ee2096c0d28325005a3c5469d807f017e24a44c8881f16362b642dc8e6f12ce26cc6cc81850db60f3c42f88e1089218b42518f7b201a0ba43298d4d101a3eac0208fc7178e118c0ee88cb069e2dfc6d19013119a3e9c8205013a02632ec66183cb0b0a0cb44ef8d4d101a0104271857911962e645d48b6f1d9e160c6b48d7504ca1e8c25686bf0afe3da2809c5791c4a1aec3dc8b5515a212b4287857f0dfe382c821504b99ce3aae6658ccd04a93eb64ef8ef49eaf02fc4948991103e2c6c56c8fab008239bc2dc8f7104b6395c29984331fe63d5c7d68ef1028e0bf269dc2b714661e5c0a384f905fa1a046c7843ca08738942718d0313493c5679080bf1252264440f8b1b175e0ddc7b8825b1a9a02844068bc7152a118c0ee8c8111960d3c3938b7f1b462ea45b58f151e3a3f1c806896711ce0ba44ac904300fe0adc3cb84f90d02160421e84b71e363ff47b78d5f1cda010441c8d3b175e0ddc7908727208601fc15b879709f21a0421e84b7078a13cc8008b6b16fe0d3c46581dd1a9a2a540508f151e36357c7fe8e6d107220347b78041017e24a44c8881f16363f1c8038f7104b61604331896710f6170425e816f00de40344ac82e91e3a2f1c6d18ba91d56330c1e588b71aca287c59385030a9a35b4735904b184a2d6482084e70d7e39c421c89d70d2613b42b180b91cbe2a4c5088393046e0d5c5258ce10cb62d9c68c8e2701e53aae6a6880d175e0ddc7908727208601fc15b879709f21a0421e84b71ede010478d83c51ee2096c2c081dd0cc602fc4948991103e2c6c5b58b7f069e232c54a80a11e2a259c43d85c1097a05bc037900d12b20ba47e3850b1e3a2f1c2318da3175241047558cc909e6400405f89291322207c58d8baf1f8e401c80689591e3a37c482586bb16aa12b45b482e71aa233d411b4eab879635947698a1f164e27d4281854d1ada39ac5ac84e70d7e275c2b18a931a8a3aaa69dc87513ea3d6476f8ed302120f2c52d8df101d641043278b27104a140c73586bf0ac62a4c48482cd00063c0c5ac88b708723ebc2768c551cbe0e9c71d8a649d973b4c1e58df105ce354467a902ea097399c3b285790172123c45b8d35184a0ccc2f489b12011410672b8355049e41040c04e8786ae2d7467350438cc63c8405f89291322207c58d8baf06ee2b645b58b9916fe1c9c1a788cb190207746a68a9501423c544b3887b0b8212f40b7806f201a256417488e70ca63f1c2858f1d101a2f1c2318da31752410c5d78f21017e24a44c8881f16360ddc56c8b6b16fe1c9c1a788cb190207746a68a9501423c54806895905d2239c4b38fc71e3a20345e384631b462ef45d48df11d0e2ebc79080bf1252264440f8b1b06ee2dac393834f119607746a68a9501423c54806895912ce3c7440684631752277c8258cc31e0622dc43a89f51eb23b7c0848b5914b603ac466864f164e20942818e6b0d7e))) (q (q (ReplayFast.packedGroup 6 0x276452583e71dfa404a7b5cbaf16d6259c7388d9906ee3dc412d8c431b46302c5d482651dca21d42b2887b0b8212f40b7806f143e140c6b68e6b1b1a139c35f828913ae158c75c8a9305fa068c0a38ad1107608cc3cb84f90d0216043218c551ed637246f28d5703013dae2288e670b06243c2f186271ed534ee03f82b71a761e5c33184f90e021a042c0843d0c8612dc1e284f30ce626cc78e8fc7201a259c17489590f9a21ec2e084bd02de01bc7658f21175e0ddc15b879709f23dc412d85811a9a20340208bc716fe368c72b824f1ef53b2e7659041095a15fc5b49007122622dc13c8c231ed232d4661887513ea3d6476f8b590fc213b45498e5f1fe13da61e58a1f0a0635b47358a9309ce1afc2b189d6a00f4104256857f175e0ddc25b83c51dee198c803844706ae216c7b489f510ea330c7f183ca9ed32ef476f8c6318ca3da46514ecb986e2ebc1bb84b7078a3bdc1a084f30ce618b425184111a6e259c78e8d8f03ba2dac73883cb1be23b2c2568b6907d60b9c4ab8cf519ce2ce445b80b918461e3c6ac4ecb89e619cc78e8c0b177a1adc7728ecaa08332dc61a8c37175e0ddc25b83c51dee0d0427986730c5a128c2088333055639b441c8f1d177a1adc5aa8265200e0d2c45b8c231ab2399c3bc85251a62076c43a89f51dbe318c6328ca2a00f30d461b8baf06ee12dc1e28ef7068213cc339862d0946104419982ab1cda20e48038e67188e3d5a803c4b7078a13cc3398f1d1e0635627f9c9f510e93dee7f081809f4f399c7748c23116d404e43a856510f6170425e8a93206205bc0c0806f000a2d9450f84c30a06157c735837b0d7d3d5e2c1890f0bc609147b54ef789e6400477b50099eda30dc6f28de31bba0604804841b05f634dc6808efb01713dae7b581809aaf178c7664d8780be0cf411b4c55984622da738ced3186a302c5d4866313ea21ec43a85c1199212f40b7806f143e140c6b68e6b09ce1afc4eb8563152615fc2568b551dfa1aec41c8f331cda3f26155870a9e333b4c4948991103e2c6c5d7837715b216e478c8e6f0cc627d443a89df1fc5356661b8c0b175e3ba46f18d589feb05e413280cd0d6e2ebc1bb8c4318162ef41e284b7087a1a0427c87971076051c17e8c6b18da332c6728ca3118e34642928ff5121e379473384509d1b397c4c788b70172308c3c785e89e67310c7338765017222dc6ee8c2308a13d366f88b690e6a0fac1738f651cbe263c82588b71a96308c2f4870b1e993b966648c4316aa05e435d8efd1cce1d9468c88b71a96308c3858ee49fa735344068b7f0e4e0d3c4658f2103ba118c5e38f151f5623340204fab817e24a44c8881f16362ebc1bb8ad91b46302c5d48b6b1ede1edc7d584b709e6198c21e867320021a0478e900d09f2259c17487cd0f2e21ec15b85c100fe12f40b7806f136618b42518fd31e6632dc81783cb1da6287c4fa850310ea35b473584e70d7e22dc4eb856318462a4c508857f06ae12b432d8b551dee310c61b8d190682242c20881db1a6e399c3788ee49e67198c4b3887b0b8212f40b7806f1eda310c6058ba916d63ccc27990011be23a342799001177a1adc5aa81791f5e3bf47654f3387963b4c50f89f50a0621d46b68e6b1992139c35f89d70ac62a4c508857f18560d5c256865b16aa1aec77e8e671a323ba466e8de308353bde67082369dcb3ba46ee80b8a05f32d45d48cc310ea27d476f810914b603ac3278b27104a140c73586bf0ac62a4c48482cd000640bc7d0c1bd12322992765c87513ea3b7c7658c6318ca000c65182cd0ac624245494fd39cae3f4c4e58fe09d1b12b45b482e7037a08da77eccc90d7605a44a44faf9a32338411b4f159a9a02844068bc7152a118c0ee8f21017e24a44c8881f1636232c1a7872716fe368c5d78ba91e2a327464f8ca11a22345c796903d0d7e259c24789b30ce639ac69a84f30a060ccc1e2882501c62c9c12d81a5064a00b475f80411f5e40f433984f3078a038c12d81a5064a00b4688848f1a6a3cb46d18baf1cae233403f82b714661e5c7a284f907961a046f8843d0e723c6c7fe85b91f323bf42c78d8511221c2c72982e905fa2d940a38de71bc227d420d80b910ea292459c8cc919863a327d7cfaf207a19cc27983c501c6096c0d28325005a1a64688848f1a6a0ccc5d48c9d0d7e39ac28189b312ce345c68a8cd519a624a44c8881f16362ebc7d08cb71dca32d44ef8ef716453b961e58f391e8a287c41d806f0f2e13e4340843d0e723c6c7fe85b91f320d042c790251b0a1c2c77289591e660bf44ef88b9164606142b2844704ca276436d887506ae12b452583cf0a8625541f3885f116e0d945ac84391f9239c461284ed03b61a4c62a8e5f017211046c388a909893e8681e867309e60f14071825b034a0c9401686991a22123c69a8cd519a6328464f8baf1f4213e43408581087a190c39c8f1b1ffa16e47cc858f1b0a1c2c17482fd1172277c591844704ca27641ab84ad1496233c2bf8b6907ce37a46ab8df120320b9a6abc3cb1e72159443a8cc90d761d9405c90311526060457e8de10abe164c5b24fa19a2e3354669879710763d147d083ca9f5f01fc15b8a330f2e3d1427c83cb0d0210f439c8f1b1ffa16e41a0858f204a361477289591e660bf40a3866313ea3b3c43d88750b82332425e816f0a9a) (ReplayFast.packedGroup 6 0x264440f8b1b15b20ddc6c18f9912cd3c767268ccd199e0cba737ce3d1aa13b865d68bb31ad604a44128b270c9e03ac52d810912cd3c66024856b031a359c2138ae09d8b33044638ec50a19361633984f3078a038c12d81a5064a00b434c89b7117220ec17e87971b0a13e42dc86810e7210f27e9c11509ce25f44eb8b6b1a65411660a8f399f2a35066af8e789f8b3f146a05019901e10fa6c3c62104fd409659388249f3321ec1968f738b823cde79b8684a00b392458b4fcb891e20e448d8fca9ad70edc55f88410f4635aa6aecd5d200a36127e1cc230806046273dccc91c8625226c0cc3f1b0239ec1a05011847a198a6becc671dbe07726bfccc91c8629526a1cca1193e327464b83b71a8635fc4fe82d91ace21046be8ae09e6701c46dd89149a7f34546888d35855634d47368d3e9e5704247954e8b8a4e0fb2746ce9112ad35266058e4317f2375427b8d489d9f13147008a629e8b38f479650179c8637644bf8dd30c953cb66f889571a773a446b84f239e4611e275fceab1d2635c275bc3e71d6e35c27d5ce5319a2332c7a38b231f3f3e7c1194f159c76112a6a6cd4d014220345e38a9508c6077479080bf1252264440f8b1b11aa294c465834f0e4e2dfc6d18baf1e2a30d461b8fab1a2a40f441c86731cda13cc15583c51d7e038c020825b1a7630dc68b8341017e24a44c8881f16362354529821d012226cc029834d077640f433984f3078a30d468a88391e5a302c5d7886d05de0ba45558483202e246c54189ed087a1204340850b115613e481c8b470f2e0bf4068883b056e3d140a3807f07963b3c4fa8df11d1a21d41738cc91e663a2a69dcd3b1cae40441278fe09a7734ec81e867309e60f14071825b034a0c9401687cd1f863dcc81e867309e60f14071825b034a0c940168699186e345c1a08c351a2a20e473682ab0666104464e8cd519a6328464f8c0b13be2c8c223826513b20d5c2568a4b119e150c2bf873507ce3aac17e8de91172051c41d879709f21a0421e87390b72261c7cc9025140a1c2c4268d8720320f2c79c856510ea332479981db1c8211043aa8a929ee701fc15b8a330f2e051c27c82fd1ee61a027e1cc371a2e0d0461a8d15107239b415583330822259c64e903d1e5a33546698ca1193e302c3318ecf13ea3ce443d8fc310ea0f2c2e0807f097a0adc0b7879700de13e43428681065a10f46bf8739051216e46b78f99204a1c2c42690451e6612b413287789a77405c48d843d09021a0428584f920721e5c17e883b056e051c7e1807e9f573c546a680a1101a2f1c54a846303ba3c8405f89291322207c58d88cb069e1c9c5bf8da3175e2ea45b583771ee2096c0d28325005a3eac0208d3b1a9a20345bf8727069e232c79081dd08c62f1c78a8fab00822ebc1bb8f7104b602fc4948991103e2c6c6218c37186a368c6058ba916d63f4c78c8fd31a9a20345bf8727069e232c79081dd08c62a545e380a11e2a3eac0208baf06ee3dc412d80bf1252264440f8b1b15b216e45cc8da31be23b847378f1d1f8e403426382e912b21f344ef8f4d197232ec78185711c963fd4256857f06da2da439a83eb1eca412c6708ce51a960bf438581471d1a20ec7cb8a65162e1e5c71d82fb09f2112c34085811526190c0c080431f053fd65d783771cde3c7445b89b31ee2096c61b8da316de09947fa8ef105fa051c41d879709f21a042c0843d1ab2399c623878f0b06178c0c08fe1000a130c7288aed0526218c388838c9e9b39bc4d9862d09463f1c78e8df11ee2096c6218c371e9a12b40bc8faf1be2332c6668d5d04aa104406f8d3714963a341ed82e69f5f0bf40a3883b0f2e13e43408581087a190c25b83c509e63db48008faf1a260d042088d371d1a0b9c1ea83db06ae292c5ae80df162e017c7b282fb0836339c0c08fe11bc6145c00284c30abd3b867e98d4d101a2dfc393834f11963c840ee8463152a2f1c0508f151f56010405f89291322207c58d8baf06ee2ea47708f1d1f8e40344b389590f9a3b946618f0310ea22dc4fa8f591dbe04245ac8a5b13be40bc07583c50c9e12dc593843d104a1a04281889d1cd61afc2b18a930afe242425682cd04ca000c56a8f971cbe17a42768e670fc2243c0a882789dcb07746f88c0b177a277c7a684ad0d6e0994772887513ea3b7c6318c651946158c5498909059a000c56a8c2b05ce255c72f8c79116e3cec12a4ee19252264440f8b1b175e0ddc56c8ee10b713c661e58f191e3a3f1c806896705d21f347388cb919763b4c4d9862d1b32277c2518eef1de23bdc17e8341028e104441d83331a6e1e5c15584f91cda1a042c088390c8640247d38f5704ca27642568a4b0afe25541f38c5508a2404c65b81db116e34ac3c780b905ca382c37f4eef975e0ddc1e284b7087a1a0427c87971076051c17e8ccf1d561cd42568c2b1fe93b4e65b8ed3186a302c5d4866313ea21ec43a85c1097a05bc0378a1f13be140c6b68e6b09ce1afc4eb8563152615fc2568b5504ca3c5c41c8e6d05561c2c7998eee9ce32ebc4948991103e2c6c1bb8b6b1e3240343e682e912ce3f1c78e8f7104b6310c61b8c351b46302c5d48e71136618b46cc89df09463dac256857f0e6a3aac17e814710761e5c27c86810b0210f432184b7078a315480484511cce3bdc1a0841106660aac73688391eae)) (q (ReplayFast.packedGroup 6 0x36160c29009a012361479c8d98a0273ce41bb5009a07a36126c6c3fb0d7205943b8809f0bf6166c38b8d3383ba34cc229820b14b603ac3278b27104a140c6c682892042259c788841f08a534ce02287ff083e34ca76fcedf0ffe188463682fc9adb07746328d6c9dbf07746328ede9a6735f417e4fc58f523f1428550219d720bf25bccb79204234ca5bccc6b05f93a060ee8c631adb3f4c2818d6c9a6707746318ede9ac7358c6994f1b986e30fc78d4ee19b123b843144d899b123a045bc8b6d1ab936265ba8d3515c135765908d6e9a6b34d46ae80f7141a0f626aecd5d12b6249c07b4d5d800228bc1ec4d359a6a3574000869507b135764ad83af01ed34d607b81a107b13e6673282e49acf3ae41448c6d18d61d6c58089fd1ace2b8277bcef7192e339468c865b06ae17bc5de8f989f7f319c7e98d6d0a06077281cce5f15213bde6be87ff008a1c5c2cd85fb013e1dc464b8ef706ee0d7c52990390a163efc3e68af1136634d41998d5d0b722b6458d881f132224a405f823d13ea251c6718d890faa33946488c6d18d601048048e5920263dac64b89b31afa1ffc02287170b3617ec04f87711dee0ddc1af8a532072142c69a83331aba16e456c8b1b103e264449480bf047a3efc3318eb918da31ac6cb8f1902a63d7c0ee4d9799ca388c64b8d190cb60d5c1e389b319c635f43ff80450e2e166c2fd809f0ee23bdc1bb835f14a636243ea90390a1634d41998d5d0b722b6458d881f132224a405f89470082365c8049013194e0a7c6488c6d18d62bc453387cd194a123c3458e6d107230ec1a08411109a22dc0ee8f1f1cb21b7c78488891eae331c39f4f099cb21a240184f6b90ea37647b58d7d047a27d443a89b319c636243ea8ce518da31ac61d834112ce104442688b7180e077478486bf09fe3aea7b5c8391cda1a2c2478c370682259c208884d116e308c60381dd1dd23c246dd86bf062201aa7dfcfbf0901329672c8c371bb60d04208884d116e308c7748de514fa060262ac311180a11145ec8fa69eaf3d5c70c8fc09eaf1b7c6be80bf047a27d43ff8045092221d46ec831109fe11142048031180a395c5078e4f0e7e3afc03f4fc19c861aea809cd350666404a804cd7d0ffe011438b859b0bf6027c3b88c971dee0ddc1af89b31a6a0ccc6ae89470082294c81c850b19c636243ea8ce52012404e8098c3b0b2e3f02809c8391cda1a2c2478c3708063f02804cd7d0ffe011438b859b0bf6027c3b88c971dee0ddc1af89b31a6a0ccc6ae8947008216e456c8b1b103e264449480bf053e294c81c850b19c636243ea8ce51a32196c1ab84170bde40248098f571071404e6728e6d20261a2c2478c3718463f026cbce671b2e39648044d979cce35f43ff80450e2e166c2fd809f0ee2325c77b837706be26cc69a833314a640e4285848119c6337c6c487d519ca365c62a8ca519ca325c68c865b06ae056473387d9138e386c6be87ff008a1c5c2cd85fb013e1dc477b837706be26cc69a83331aba251c02085b915b22c6c40f8991125202fc52990390a16338c6c487d5142232446368c6b186a30ec247834112ce1a2c208858f109a299c45b81dd1e121afc36f86890c0200c472b80b30dfd365e41c8e6d12361a2c3e6848f186e376c1a084110946213431688b718463ba46f1841b023a281411b4c559cce35f43ff80450e2e166c2fd809f0ee2325c77b837706be26cc69a83331aba251c02085b915b22c6c40f8991125202fc14f8a532072142c2408ce51a32196c1ab84170bde33446658f57107239b448d868b0f9a123c6ed8c2b18aa365a809c48119a2332c736891b0d161f342478ddb1dd231566e48de5030237bc2ad4f57847a198c81c850b1c4632445de8eb918da31ac61a848f12ce1a2c2c78a6703ba3d7c78481530d7e3c6436f8fa70e7e320c6f5821a9f4f22245118030a01335f43ff80450e2e166c2fd809f0ee2325c77b837706be26cc69a83331aba251c02085b915b22c6c40f8991125202fc11e8663053e294c81c850b19ca346432d8357082e17bc7118c91177a3ae46688ccb18da31ac39488ff0a5a123c0c0868b1e8e37bc2c78e6d1cae299c41c896703ba3d7c78481530d7e3c6436f8b3d1112086c641873e9def324461c848f1afa1ffc02287170b3617ec04f8771187a259c41c8ef71cda294c345850b20713bde64b8c95192623541af8b1b06ee207c5da81dd13221afc49480bf1e113bbe7268608a017394c6688ccb02ba38ac4774d4f89e6353c80589b29d1b38f46f88e351d1a2542769c6db079d3ce661f8c3d18723ce2738cb6f16da1dcc19a829917753cee71f89fa9ad335a416c4d539c720a72735cdd9024e2fe41314ed598ce0bf431087ff1da93a0e0ee8c9d192e140c7418e6b1aa540be21c84ec9eb32fe46ec89210872222c1318e9d9d3a119a787c1091e1d3b967328dc31b722caa798ce5112c63cc269bcbbd04a53ebe6698cd9118d356640e8dff15253bc6611878f136217a27c1cc13181a30942de85709f2f2c043354d4b95561fe45f8504b80d2110c5908e689feb19442a74e4b9c7e19a2781c8f508e13d3646a8b1aa01b207c4c84fc797b609a27a7cf4f06813e667118deb190e220c10d4f05817e207c7824d838e7210f434084f90f2e20ec68a8b7705fa051c0ee86631dbe1ffc31080bf1252) (ReplayFast.packedGroup 6 0x194436351c38ca202ea8e0c651070146fe32880aaa37b194413b51bb8ca225ba68cc16d11da3462673c16d0bae339a789c16d1e2533060b6850d198146e60b6872aa36f05b45b351b582da2cb28d9c16d0e7546c60b6869aa35f149c1038ce6a35b149c09a8cc096ef149c53f8b769bd3149c42b8de8a357149c33f51a98a4e1d228d3c5270fe14696293849ca3470f4c1a18142a3430f4c1f58ce69c1b0f4c0428e0ca33f0f4c3728b76a33b0f4c06d8de8a3370f4c14d519987a621ba8cbc3d30569465607489771b89464e074817b17e12eee0748905177534de07483591a6d46460748ae2a31f03a43a2518d81d223128c5c0e904b94626074887ca30f2a640738c16a30b2a644f58bf09dd32a642ae8ee8a3072a641465181953205ca8bfca990e8145f62ea82831c1945ee2ea88ad1981328e2ea85b7194545e62ea81d31bd145de2ea8adca2eb175457751738baa28d28b8c3fd0cb634628b7c3fd0a36050a857c3fd071642ba8b6c3fd10b6328a8b5c3fd110a2dda8b4c3fd0431459e1fe80fea2cb0ff43c8516387fa150a8b0c3fd0aa5457e1fe8b249fcf1c4419d8fe6a2bb1c4446d8c16a09b1c441e1904ca2b71c4414c8bbaa2b31c441dc51578e2227428aac7110e29454e3888862a2a31c442b4514f8e2217ca620c65f07c631028a6c65f003237128a5c65f0cf62eea8a4c65f04ea3ba28a3c65f139e34da8a2c65f10d9450e32f82e2a283197c3b0513f8cbe058a7e9cae10e7e109c0c64f9795c21cfc7cb8fd2a27b22bc4f48d18a27722bc0098ce6a27322bc53c8e0ca26f22bc3098cc0a26b22bc1688ca2a26722bc3988de8a26322bc268512f85623f9a896c4891fcd44ae4788ee8a25327b4774512782fe3ba2892c7fb1dd1448e3e68ee8a2430404620511f83f6310288ec5d31881446e25d8c16a2330dbc6e2511784e62fc288ac44f17e1444e2aa8bf0a223278c826510f82be34da886c8d11a6d442e31d8d36a213194c69b510794162eea882c19f1775440e2bd8bbaa20305e468c50ff86e2346287ec5591a3143ee05e8142a1f325a467350f788ae383287ac9a3198143ce58590aea1e3076465150ef8d6e328a876ca51194543ae1868b76a1d31ad46f450e792762b1a872cb0d1025438e10e8a52a1c324a405f50df92da170286ec49902a5436e7ed81330399436642f83649acb2c9c6b250d58ad6435286bc9fd21ab11846b150d39c6a1cd425680150b7d3bb67298eec9d7f392475f50d19c921a5c732835b0b8e017c67c8a629f5b39747d64ef59cba3bd2750ce351d413e9e72e8fa69f5739747d5500f9c92403a7b2ce491ec9358671c8d609ee737847b94f019c9230646808f00a19f397459150319c7240c27f0ce531fc143367298004a197397403650c99cba0e62726ce4d065d431e7268504a18b393445350c39c6a16fa860ce3514b142fe71a86c0a17b38d44a850bb9cbe1bf285ccdc7018d42de72f8322a16b395c33a50b39cae0a4a858ce57033138fe71f814aa15f2efc48050ad9c7e26e2855ce3f0c4942a67328588a14f394c2ad50a59c46086a851ce6510c9428672988eea13f394c0be509d9ca60dca84dce5d0ef1426672e890ea12f38e423850959c720272849ce5d0b05424672e8b22a11f39544c5508d9caa0882845ce49086d42267248b16a10f392412a50859c92017a841ce390dfd4206724863c96ef2ddc272507f9cca2caa83ece3f050d41ee71f818aa0f3397c49250779cca1b2283ace6501e541ce72b86b2a0e3397459e506f9cba08a2836ce5d0c0141ae72e8408a0d3394c0f950679cca0e6a832ce650efd418e6e48938a0c3393424f505f9cce10c282ece6700ad416e73389c6a0b3399c3ec50579cba1e6a82ace5d0061414e724867ca0a330644a5504f9c6a2852826cbbf12853f9e62288b0a08f39344244d739be602026bace490fbd3cd671a81e09f0f37647c34fe398fa38cc4884fc199923f02735ce431cd535fe6638d7e9a6f302c69b4fc79c7a3f1a758ce191d613d9e7248f669d5739247554efd9c863bf26a8ce3d1aa1406e729901a9b23390c6c84f479ca63d1a767ce651d9d3fc671c8d589dd3376c7744f339cca3cca7b4ce5312be370c2e74e6f998a39ba7fecf1b1ff934d669a8442a00f332470c8fc0a0833b1470490429ef7393455c89f1045e1a92762ce2518d6333c6658d031d6a0d9c64284e305823b142ea8bdd0d9e17327dcc18114262642821cc43199e332c75a90431f721272765c5270d0d3dce7298a5709ea2d927c3ce4300d60a8c325500b9bda402a776ccd1199638647588ded07ce3bb42ad4d6b9ace18a46b5832d03b9350e71f88bc9aab38fc28f50219e561ffc4b3823d0c42198c8108d5510f60a240a985c11a8612f47c381dc9aab259c6aa887b1ee622927abc3d31079405e4ca8bf9202d3c2614a831b1ded3c7e2af89910fce207a736cc93192a35c475f87c1194b37a41fe88ce994f1f045af83fd115e25743098cc118fe2f742e64ed99c9a04b2785cc7f0b993f4e373830f09ce3f4c5b88b6d1e153f4e76c8fd29e7b217c47084491e79404e01683251a7f06946a7c25b1ee33dc407183c51a9e0ccc69f84f3202619ca788cf1112cd3d7e1e284b69e57259c7958e829b1b36343b189b29b1b2a1c6c64f198ee2365e04f8f6b8bf636662cd87171a65))))) (q (q (q (ReplayFast.packedGroup 6 0x4b4e274846325a3476c76b52cf9c3e47ba966cfb323c62ea46b452cba1ba2d0c8ed8ba923c14b265b78b73258f2c848f54f199e9a3c6480692c5a1c24082961c9b124754b065788c2b0e5215b48918dbb24214afe3568ee8a57b379c91d52bb8806448a95cca3d1a8d40ee2c7903aa56f305495ad1d31e5d4ace7398c3b1cf14ac680091d0a55f43347f084c31ca14ab67688f28a557438494e52a995e2163c8c88e731f92009c6ee912aa54f372c932840d02d6454483d508f9166423a952cf8f21cf49b461f8c3d1872439c6bc8d0f1a263f72951cc0d181e41bc3e7906ca543304c6068c250ae14a7e5da8fb3175e32448f18d68a53b08f4811866325373cfc93952999bd6420a94bcd6722754a567d8903f25134a2473e5287975e35a49438bb523b63b5c6b38f611f52198c79f52859e6e3d8494252259922388c70f8df11bd6354c8418c75156e0dac912929391ee44e2948cc891916354a947cc0d181e41548378e6709ee395c9468e2920e94a3661e8c3925173f247ff92899a1a39e2634ce771d863cdc5da8baf1d0a49c69388fa89f2f3e5c634873f0eb60632634cc6518d235ba943ced31e794a163318ec2a507340465352818f8200548b08d931e2a23d46a9527f8a02158c93ed0bd24f736546a94f459bd633146438d511e8a1f2c93cc66d248149de6438e23192a337c6808ca7217a35c4638866d1bd2489a93ace1723e549ce5da8baf1ad549c68f28c911dad49be5dc8bb71a6a39a61308e68a4db30f461c858f1f7949ae9358bb7176a2ebc8f28fa9193632646488d5d1dae3b72935cbb7175e3a146b48c9519263b746ae5269990a1df46b852679986331c7c08e811ada3f4c6ae4e7f9c92272c73f4fbb9c9237c47dd4ea9977a388c7544c559c86397462a4e959c86332474a4e69964201a47344f2d998a38f47964efb9c92306477d50d780d2151c4eb8ae1084e435a86ac0690a8e275c39f804921a93c0e71c8e131e053d166628e1d1e8949966ec8e43081a192a7dace491f6941466d6880f001e4142931cbdd101e1b1457452619b5a19445ab9050a4bf36bc32887db0ecd3e2e621816d155a3e2a92ec52710d63c2a92dcdaf01d227243b3525997ba03a40f28ae8a4af36bc54c86370ecd49565ee8a9914ba2ba2929cd0b0baa290c06a50a5977a175418b90a4a4a30ff44ae8f0aa49f36bc38880590ecd49365ee8711097e2ba2925cdad0cbe1eec828524997ba197c4308ae8a48f310c457850f1f15418e68288af0f4e418a922cd0b115e213c06a5243915e03e47855241977a22bc4c290a4a47f36b41009050a47b36b41e49050a47736b40f69050a47336bc1268766a46f2f7416f8ae8a46b310c09c8f8aa467310c19c8f8aa463310c0588f8aa45f310c3878f8aa45b132c785522b977a223c8525229977a046c8525227977a13c48524d599c72158c6ac4f8390522e6c7c14ec9998a38f470f8c851be238d42a8898f1d920b9a7d0cdf11c7a3e8278bce431e2d3e4e62186e31f2548966458e3702893d4e6838f52a447341c73181b0a443391c66681baa43f391c6668834a43b398429d4d7797b638f46bb4ebb980e390c75d521b9cb6335406452199c8e18727dbcc131f6d485e7238238a42b39040544ba39c6e2e8c17c52139bb2390c3f652119bb2390c035520f9bb2390c222520d9bb2390c131520b9bb2390c32552099cc2007a903ce3b04dd481671d812aa40738ec30352019c8633242dd51ff9c86332452a51fd9c8211028fdce410fd547e67218cc903b547de72d8cd50d3d47d67198c7d143947ce6f88e3d12ad3bce71e8ef2a3e337c471e8a64a3df38f46f882e6a3db38f46f882e6974f38f46f885c89ca339445d38aeca3d701a42a389d70eb6435a6cfcba71b3d3e466098f909ac72c844eb8a811ac535ce60c816d13e635ca8f4cc190a4e19846b94d65983222bc3fe8d729eff30640c18d729b0b259c1018d850db61f0a787c9671e1e080a769c9671b0a3b4a86ccb59079643647bf4ff996b20f2c7fc8d649f0b2d6486c8f84a04b2d647fc90249e1b2d640758f0c9e870f2c7a184490b09479e1e58d6501d6193a7d4c1dd1f521afa7d9cfb303b93cf679e81dca3cb077419683b6a3c7077428185a4a3c30b6435181529fb70d0424780b910723f6c8f081330b5147864648d8ca0530d0481488b6a3bf0d0445b8d8d07761c9281fd03f068147761a083bb06993d7e20d80411122251a7b6c41b06ee3db47af4f11883601047b687b69e4f3c9c20d4f2f9e5e106a6cbc3770abe365c56c80649edf0ddc0208f6f096d353e1bb84f31ebd3dde7bb83769e333c641af83769fbf060413c8d4f1fbd36660c082791b32284c0914f6b9ed60a7c0c04fa38302353c7d14d3f9a7e1c0413c503384f240cc6cc501385fa01fc8098a33028d361e17e88751b0e3c427b0c2fd1ec2051a8edc0370d7d476624780b90d1622aa7eecfdd091d3c9605c88391e4a22aa7e4cfc901713dc67b886430abd475e3f3855e9fd701fc7f58d32a06f26cc81b82369a7326cc45b8d390c593e3e7c789b2a3ab26cc0298090a3a7281411b5001a00208da8e8c04109e61eda804c041130e251a73bd0091ced305e4078adf182d2fc6407865d17e1473e4078466a39b203c02851cb901e238a6e2c65107e237128e4c65104d9471e3288b0ea38b) (q (ReplayFast.packedGroup 6 0x15e477b53ef9f7e40945cb8f371ace3a1496c8c911f523e347e287f7266a06bc69c53ed9c2e3f029f5cf7d1f814fa63908f32a7cf3b0c331823d21c240347bb8d111a2a4dca9f2cec30cc608f4870900d1eee344468a93dca7c7225c94a8d39256d31862cb84031a814b16955901525894dd65d78ec30cc608f4870900d1eee34449ba4be995e24de46e18db92422484c5f48c6127c34c3c6a053df8d5a357a9edd3dd0d124f6a9eec59708064dca9edd07120ae1b7c3949372a52b4cac9928ce50752225c2fa9294a6eb34549ba53d9a70e4efa955c739087a35f4819901525554f5e0b5917f0e0641c482b86df0e5240aa753cea7218d4f1e83890570dbe4f1a9eacda510a244229c1c52d1a794f3e64b93ce9e473c8c86353a199ca4cac9928d79172e35ac9d0935d18aa4cd47f49376a7432ecc6028dd9172e1fdc533904f266a2f5c9d08c5520de36ac1d485f5150a448492c911298d335f46b38e771fe631a411e90e1201a3ddc64b9382a7a74ea49de8ec2a7a34e9c5a190dd23c2479464b8c911e6e476c9e7cbb5277d4f368268f66a7973f5c6ba53c99a0639f29e3ce790e52357a9e2cdd51f0e484473c80271abd4f0e5d88bb327454f0664e93bf9eee3b0c9ded00d0cc6438411e53bb9cb2178c8848da51ed54d3e86e8ec3269d4ee66668ccb210d4ede7ce823ca7172bc46028b95271648429dace590bc644246d28fb8a0234adc9b593a9201a40429d9c9212763088c9b953afa12a4eb67059074a7572ecc5d88c6d18ce09241a790d6a7533ce481e8f76a6ab30149aa53a79da63cf29d2cf85172e4cd29d1c62f0e4e09829d0cb8d18da319c5d8823f21ad4e7e2f4939d8b2e100c4c6928aa7373334665904d21154e663f08118a72f4cac9928fc521ce3e347618fed0cc608f4870900d1eee344468a903aa69b2e545d68bab18da319c8278c8126994e5661284eca72712a49c8cde522454e3e28990a0a71b30ac891538b9b7244229c4d21117fe3b0c7c053879a2a34449c2d03f26fb4df473e529b9ace4e047425383a706327494d8f76a707359c7428ec31e6e4e067d48ba925b14dfe7ff8fc926fb30d473c537b9752476a9bccb9d159644229bbcbf9132a483a9bac5f507524dce73c8e72a6e3225c75d8bd920a94dbe61285e8a6db4cbc7c68fc515e24cac6718cdf180e3e1c9088223208a40047af536b99c6337c9a0536982ea3fd49ae88dd24214d9e61293658fc213b29b1ce9b210d4d7e393862f21ad31565d98b97180a376462a8bb317622e5c6028dd917aa2f5c11f920f04c205ac1b1917f1b5649345f8870326bd315682787730fd22c748c5917f014a484462a8db7150a4b729afca8520a9406664b8f372032299c9af8ec30cc608f4870900d1eee4d866078c0d20a94d7e79b889726be325c995932519ca43848068f771b023ec29afc23d0cc63b0a826cfd723d94066995932521ce4d429accce526564c946bc8c05177a49cc6b58bb117664d640a4899526ba483c0b583630a9223748a79019238e4cd45f78be1172609845c2862f1706087c8268c5d04820cdc81591491bca377485a535d8b1e17d41d48fbca6b73e347e287f71f7e4cd4812535995e21fdc6028c6d18ce2ec45d99335132a05245c9920f21ae22fc5c19110a6af491c2e39074a6ab4d4c7f68a6715e2338c66f920f09fe2f6482a8729208a400479353539fda338c66f85f5075241148008f26a6a3325c7e28f8d1d863fb4782c6631eee3c1411e534f9e6e47929a6cb8121ad4d2e5d98bb118da319c393862f21ad4d266368eb918ce43567e98b6f16e62dd486a533b93be4cea9a3d1e51d863cda9a2cc15268740047af5341982a4cfe8008f26a67b338c958533b9f363aaa99bcf8d1f8a1fdc2c39015266e34e2808d0e120223b0a99ccd8f087a35f47b58fb925574aac7bb53378a3a3024827533597f64cce0a4904ea56f4cac6718cdf256d4cc633b8ef6a65f4cac67191d320114cb6601848d0bd14cae6be8f4d1e324034955517ba2f62f742ea86cf1e154ca66688ccb1c5e429a993d24116be42f2992d0e319c640da991cf5b12b243847ce90150282077c773923b00c2378c82251e99a0201f48f453218bc6244c865531f99363264899531d99b63c9a98dcf1b1abe19ca98ccf390ce54c5e6018c0725fe3e0298ac3852627119486552d59c4e1b8c504924725a94c4659080691a6a45e2987c7290bea448a986cf8d1a0639f2985d0231da14c2664a8c931bd14c1e66d9000a60b33848005303975e2ed47d48d68a603103490652ff9cee3b0a97ecd311a4e432297dcc9d22e135b638e90ae9d033efc7408d6d22654be649082231a813ace70e8cc506ce321468b8eb91e5a35c448c8c7116be005489d8eaf1d6633b48f64eb39c6a33646698d01190a0d9c7598950a5ef3fac80687391eee10f481092f59eb63e72979cd3d219a42cc261838d22a63942859cd3d219a130c85952f19aa64bbe6c99228a5db3ea46b452eb9d2247b2974c5e313be0bec8438f4711663f42783d1e31f6632446b44d339a6600442de8f069b3b36746994ffb9ff6354a973cd791f1d4b968069033027e3faa971cde5255d4b86466824f25bf3ee47f5506b8dbe41aa96ed24d011e352a96dcc872481437e74290df1e6e4b646488fa8a5b3479476b52d7984a444a96ac5c71f31) (ReplayFast.packedGroup 6 0x37bc53e942f288b429428954439906319c2f88e6d1f395106a1d8fed207a363c21e8f5b1f1a3f145338ce526d640fc6688ccb20163d3c9f78d5f1cfa39e471790a11cae272c629847b1f3950fe7f68f8d1f8a2564672936b207e338c66f868918c22ff461281190bd210e48008e791e4e357c60e943d8e52448aa16cf931f714106751922aa86b22ec827543788be3bdaa12d43b1fda3e347e28af126a6483a9dad1db21b94fbe3948c2b16664fbaa17ccd1199637bc71590a0a0c30c1c830543b9fda3e347e28af119ca4dac81f8fbf267a50eca058d39285e505c7a7940125fe4092a0bd417207d4fbe6ee9122a85f33949b58fed1f1a4cf4a1d940b1afa50bc7f9823d21c234e49f7903d1b1e10f47e28cd119962e749ea9407276a50947dc8f4f1e8e0c6c14a8d19027550ee9f7933d1fda40f46c7843d1f1a3f147df8d39287650dc9ea943520823fb47c68fc526d633943ee8f4f1f3e39f47179042a0833ee4870823d0cc63b0c81254359fda34e49f78f8d1f8a1fdca1a8fed1f1a3f149f793d528764cf481e8d8f087a093c7dc4f9f984a1ab4a0fcddd283d50dea1d8fed1a724cf4672936b1f1a501c1aa8f4ea80f33949b58fed1f1a40fca039044a8773efca1d933d286e0d9c7f68d3927de2ef4672936b1f1a40fc7e28d7d1f3e438411e86631d863cdc94d93df1fe6331c8208e7d186a39e4292942ca8773e7c870823d0cc63b0c81254399d1643f29efcb9d17fa2bc497c9211241e36e4093910927be39e2a1bcfed1a724fbc7c68fc50fee3e7ca1ad0e1047a198c9a7934da69230240d7934c9f3f3fb47c68fc527de4f545ce8bbd267a40f46c7843d19ca31b46688c6b19963e7c9da8fb913fe3d1c289813b1d32328c3f7909b0a4a3464a19ce2f1f1550ae9a482a928614f165fc93c4a85b50b48034f9f9f1a3f149ea8b9d207a363c21e8cd119964ed47cf8fb8a82f0c6c14a937ca84b4cf47f6903d1b1e10f46be8ff3047a43841278fb89f3f424c7cf8f46a7ab2e749ea5431a6922fec9fed34d26914fbe99e936b1fda3b4c6728f8d1ace4fbc9fe92d91e6e50c4a0592ff285e3e12a18cfed26d6359c96c8f371f1a3b4c672903f1a7232141b38f8528622ff47f6936b1ace4b6479b8ec30cc608f476b8f8d1f8a2bc47698ce5207e4e9c97c9425282e48448ed8dcb1ba23614a158f42a8634bfc6639431208239f461a8e79121647fc0068e8b1ae150c67f6903d18da31ac8788ea3200d50be7338fed1f1a3f145788ce526d640fc5fc93c5241e3d3c093831b1cf150b675e9098a85723d46628ff1285336546b854279d1e47fa822cc251fda3e347e2895919c6337c5fe90011e4e26c46ef923b0bd2222c4a2843922464112a12cc251fda40f46c7843d1eb63e347e28af119ca4dac81f92f9180e4f147a785331f3a508e4149404a843378461284a9283f1e3c891541d94ae3f82a0dcf5d1f314ff69fe93eea8333a3c7e053fd99064cf46678ccb1bd60d9c4419241214a2d7c16088c7197635c2a0bd2f926ed4cde74a9092a7f737bc0888ea8a6cb233475f5403916a4cfa9f7cfed26d64cf49f78ec30cc608f481e8d8f087a3d6c7c68fc512b24e9c5a18d6719ca33346718ccb19be500c99e93ef1fda3e347e28af119ca4dac81f93651e123d3c69c93f128024bfa9b2cce526d63fb47c6903d1b1e10f499e93ef1d86198c11e90e126ca4fec7ad8fc512b233346718ccb19be4cdc69c8c25282e30946438ce526d63fb47c6903d1b1e10f47618663047a43849fd8c911f8a2bc481f93a721ba476c6f59241244e42943dc91a50a264ff47f6903d1b1e10f47ad8f8d1f8a25647698ccf1996401c65d8cc3118e3d0c72789df265a3e729fed2ff180e4f14908920f1e9e36ec27f900b1cf24ff47dc5417a69230240d785e91cbe400479389b102823d3c7ce853313be4ffc8455403a5b23b5c8f093492806399c69c8c25181206bc2f494051cbe3e7480088cd21163c9c1ad89b11e9e0c6c14a913ca8072e5c7f68ec30cc608f47c68fc50fee3b4c69c8c09035e413ca018f84a817502c81f54158f1e504e1aa8f4ea8233df48528dff1f81503e5fe8fed1f1a3f144ac903d1b1e10f46718cdf1c9e244c80a87e1281a4004793540d98420504276540b88d615e49be5409a676193484954078d261e3c6a054059fda3e347e2895919c6337c2f48ec782824cfaa01d0e11fda40f46c7843d280622ec76353ada75a420aa01cbfb172e43847f6903d1b1e10f47ad8f8d1f8a0ba43fb936b1da64e9c6728ccd199e413c9d28e33171a22ec8ed901502a2431475284472192426472c85e3119a0d547dc8f9d1e9e4e8c5d08f72a803301c9e253ff9fca424a9fecd5f0952448a9fdcfc51cb20c2c0888e7d1f7230ac9c853f9835e4cd29b2cfed267a4fbc7618663047a399c99b8e671fda4dac7618663047a438481e8d8f087a3d6c7c68fc512b23b4c672903f199e332c6f58d3925f2309497f8c871106489c92091a50f72401c5f98cbb1986231c7c28f431c9e277c4898f9d26ca40529fbcdeb1c3249040d187b92532401c4668cc31f3a1aac7a15365891a4d929fac519267d4fce8d29226a66f3244870903d1b1e10f47ad8d671d0a47947d490dd269237ac5cb8d39035e4d2c7ce8c871106233499b8ea8a7df3cdc8f290dd26924fbc7f653f188d6))) (q (q (ReplayFast.packedGroup 6 0x3ad499c9211255212a473953c3a89631a4a278c07184a2ef49e88c911bb24cac9928d671d0a4d245cb81af27863e3499793e10fee1dcc3f48b1d21ce4d448bf8f371f522ecca2c9377242249346db8d4aa6b315449e64c55a8964cac99290e71922359c74293511e6e3ea49bb9018a61f1a2444b8c07184a339499593251af2512c5788a6712b2484490781191b76317c9878c551e6e4d849f34c55984a301c44b8af1242236ec987868912b204649078c5f1b6e299c6ec8d671d0a49cc7d4912117664ddc9b89259011e444a9d0c689112e3094a258bbd27a2324499593251ace3a145cb921521ce4d4479b8fa9274231549ac93351fd2405a90acc071bb21fdc5788959209e48449078119171a36dc6e58bd518be1a4488992152492286aa2fc58f180e48447c382231f7951769bb9018a8b737ac6438ccf1996220c1b39241244e2d7c8d288c7197635c2a2cc223124240aa9f0c1af172e413c4418c872896325c6f59241203217b44138e33199a338c66788bb2556244c86290c7137a48227d2cccd1996277c9a5c8cd210d4f1e9958ce319be09ac07792ab28261f84a0692b4a89f4cac992944f1f6140667698c911ace3a147df90251f0a4a569e78fa8a793512c5de93d118d24d245118b9719ca4cac9928d7928962ef49e88c911ace3a1471c93c9180a512c3fb904f252a40649395295a896325c7bb900d21c208f433192951d863cda9e4d0e726a24d7479b8fa927424d6462a52959922359c7428fbf1f523b0c0a49024a8271ce421e8f5b1afa3e7494e92f6a89f512c6488c691ace3a147df8ce51f8a36049ec8af11e6e3ea4a27941325124ddc8125413990e393ca258ce51b024f647df8d3928264cbaa27cce528963f146348ccf1996513c94a8c83251251349a98deb17d242947a782c127de4f22a27d44b19ca36049ec8fbf2786320c69c932f06ce504a9a9cfc5192e339422f8a7d1cfa4ce4615935297d337ac7e28ce52896325c6678ccb214a0b0428988c720162fd468193391cfa4d4e6f2930ea89b320c6488d671d0a33946c0944b27b23cdc7d48fc514ce325c3be855125564bdc183905520e214b472b86ef267250bc7a75289a07e0ea42fa9288a52b32446b38e8519ca3604a2593d91e6e3ea47e287f7177a4f449a48b97266a4a5462a54139106504c81254439bd60d5475454139922359c7428ce51b02512c9ec8f371f523f145788bf9132a482c6f58dd528263aa29adcbff1ba23e1a9e1cc911ace3a146728d8128964f6479b8fa9177a4f449a48b97278637ac9ad92f7265e277c466943b9106321c75454259bfe4902a25cfed1f1a33949b5944b284a4df47a78e6728763f144ac8a67207e338c66f8d39184a1a249f78d5f1cf2400479389b11bbe4b0c773888d18ba41529bed03f0de219dc9be534d9ace43749a68ed6a6631bc49985425a8763fb4a1286891a715096a1d8fed284a50fc69c535589fe39e2a25d43b1fda512c3448d38a897512c7698f8519ca4dac7f68f8d28964d547a794431f7e513411e86631d8640929aad35526a6331ca21944b1da6386c7e087b91d323e147f68f8d1f8a40f46c7843d1ace3efc96c93d520163ee4870823d0cc63b0c8125353a8963b4c7c29443289650ec672936b1fda3e3481f8fc51ace3efc96c902525fe4d4c5f45443a8863b4ca258f84a8874d54a259425198e3244a1d8fed1f1a3f14533903d1b1e10f4672936b207e359c7428fbf1f52510c9aa944b284a331ca1d8fed1f1a3f14533903d1b1e10f4672936b207e3504a2793c6a8873d3c69c8c61278e510c11e86631d8640929e4d3c9118d515e1839054a84b3fb47df8d39284a4bfc8125355a8963fb47c68fc50fee3b4c69c93551f0a51066b391e525b243749a653559fda34e4612936b287633947c6903f18c23f144ac8ce319be2ef49aa944126aa512c7f68d391da6386c7c28c91184a3fb49b5943b19ca3e3481f8c611f8a25645338d671d0a333466591e51f52515c86e93c72692395c604934b0bd23fac72f92991f4a422aa20cf4f20023c9c4d88ddf258617a44468bf328814d566488fed1a7250949b5943b19ca3e3481f8c61207a363c21e8f5b1f8a299c6b38e8526aa4bfc11e8f3721c23ea4a2b93c71e9e1bbc4c493ef1f3a3ee47c98e7ca84b30947f6936b287633947c6903f18c23f144ac8af1180e509490881191b76317c9f05457990e32447f6936b287633947c6903f18c23f1453387f7207a363c21e8d671d0a47947d490dd278e4d2472b8b97181250bc8278fb917ae14b482a4ef9a00e3be480553298dc64ca2a26cfed1f1a33949b58fc528764fbc73e90e1207a363c21e8f5b14ce40fc6b392d915964f54a268fb90dde3e4c7ce4be994ce2b2c5f49054a6ab3244a1d8fed1f1a3f146b38e851afa198c7f98ec31e6e47947d490dd26aa4d22a27cc831cae1bbc4c4944f1f723fac2a88ebea8ab3a8c80354538aa23afaa21d0e119063d6c72b942f1f7217c4a2185511f3951466c99298a89f321c6688ccb14fa50442898f469a832ccc5168d40a89b314c82b8e791666357aa25d43b1fda50fc69c54498c724202a23ce27248d5106a1d8ce526d63fb47c6903f1f8a4fbc6af8e79145a299c81e8d8f087a314c82a89890dbe35ac79b8ec31bd6401c33187b9047a3a6487094411f713c767658f1ca85f) (ReplayFast.packedGroup 6 0x4e2c73390991fca4ee2a32cce526564c946bc944f289631a46b38fbf28ca5004a25946b242a4f1ca2e8ed31f094f1ea27929b1da63e1290ad46b204a3efaa00d3971e6e4b648128b9d19ca4cac9928d791f7a439c6038c25278650040b583630a92473c08c85e9087245748158c1d0d5a4522a00cb9d1f7a163c603945f241e36e4093910d1b361ab46868e72a57f1ab45ce8dbb1b724afc88653c39f7a301c6ec917f2306517c90781191b6e269c8c2546ba8ca513ca258c691ace3394a35944b19ca4cac9928d79278650049e9944f193a3c1463492152692512c64e8c0712b24f1ca2e84c71d86198c11e90e1201a3ddc6078c13187230f4a348ed310ce05d4603932b19c6337c7508cc51e863744a334ea1990a3274a258ccd199e332c7508d711ce61f0400a8e791d4a3f3c2928fa528263dec9558a9f218951a66bd8f831736504c95088cd002251a499c546ba65e3e349e9903f1e6e4f7c96c54698bc64aa2a33cd7728c3146495a5215a8964f0c64e87f718d2301c6128ccd199e2e5c82792151c6622ec955891302a243141538fcf26a22edc9d0545d993a5172a00cce526564c946bc93c3193a1fdca25944f1ace3cdc93992d928822e749ea93392776093c954c367193a33946688ccf19963d1c7d589a91fee14948d28eb522014f0e4ac8af1289631a46038c25289e376439c843d1eb64e9c6b3928725363cdc9d09377241e484408c91db1b6e269c76b8b9d22254e86111892127cd5196995932528ca4e849e1936ca8cb3f147d84f0990a236948a3536d9da63274a25945b1f0a517693993bea8b740947df53c3a7423394995932528964f0ca2693531f614f0ea258c6917f2513c9d08c9d1e0a1fdc6668ccf285e4d2479b8b97209e4f4c71988bb265e4aac4898151218a0a9c7e78c5526a14d2e6668ccb26954d4e6c093d8a89b512c634944f1ace3cdc96c944d193a512c9ea933917f24cac99283670bc63ec464e944b27aa4ce45788ce5207e4d4c61a8e790a4a093c7d5544d9a724cba909d3c921052fa674891f2a6a73274a258f3724e63ddc80690e1047a198c7df8f2919ca40fc73e8d0d1cf23e1c6ea8dcb1e9e3bac3ee88f520163fc49e4cf490a25514e4ec909298ab2edc9df5351a09e2e34a2593a31f4a504a782d3a7168647849a78baf1e0950be6b391e525b24374a1853a199ca4cac992944f28961ce421e8f5b250e4a6c79b93d91f614d569a48c0527f93fa6a278ed31f0a4a6a9ddccd31eee4eea7dec58f044624847de544f9922325ca258c691ace3a14a278e671fd24d546038689274230dc61d92b720223e3479b87a91f8a3ea45788a672422483c9b88c871baa2f64296928b20e24ce472b942ea7431a246038c2528962ef49e88c9126564c946b38e851f7e4e849a48c83261e439c9a88c551e6e05ac1b18fa9239e4f5c2f48e5722ba14640a08f8128263314a2953559fd2513c733944b192231a46b38e8526aa4f2495b90111f1a3cdc7e28fa915e24ddc80c53c9a6564c949e4932b264a399c7d8944b177a4f4451193491906393c648935317d2484a9e4cfc51f614d569aa8d39256d4d56995932526aa4f24a258c69289e3fa499593251cce32449098fb0a6ab3f147d8521395e2512c6b38e8519ca360481f8f4f27b24fbc6ea8f371cfa484c7d48d0d26a94f26a258c69289e3fa49e48c831cce4cac9928fb1289a4d4c5f453c9a7923fa6a27944b18d23efc6338fe9180e4f0c641945b28ba393c414941326da512c634944f1fd24f0c603945b28ba339499593251af230947338c911ace3a147849019042e51942c790e726a231547e48f3702d64aa46ea8fa91a1a26546cd915d13623d629b6d32f26da4f4ca008dd10e5e3e046628e6ca8cb2bc4908920f1b76375409391232515516e733932b19c6337c60a8c3718764adc8008f8d1ebe1ea47e28f0915e2516c945545d9fd2399c648944b1ace3a14a2e8ce526564c946bc8c07184a399c64b8f0906ce220ca0094650b1e31547e4816b06c6473ca3085e8a8bb4cbc7c693d31f8a3cdc578945d1f5151966038c251cce512c9958ce319be2bc44ac9211241e04642f48dbb1baa317c9458fc91cf2474c8918d251e5e12a40a093392826518e2198faaa80333947c68fc5207e3d3c5789400a8c326c48ae53c3a89631a4a278fe9180e30947338bbd27a24cac9928ce526922e5c0d792150b1e3f147c692b7265e35e47848fc927c237543f4917f28bd3fa67f493c31a724cba9e1d44b27862fe480c4fe99a724ada9e1ce6726564c946728f091f623f147a78af128b73754908544f9922325ca258c691ace3a14a278c3718764adc8088f8d1e6e1ea47e28fa915e2299c69c8c0728b6225c3449371242214b46438dd526724a2c0ae942ea8b7513c60a8ce320024cac66f8f5f28b6512c634944f256e34e46038f8d1f8a1fdc5de93d127c24d22a27d44b177a4f446488c6926564c947df8ce51af2513c6128c072786225c34493a126924c3c2c790e726a231540b58363239e17a472f915d136214640a08fc91f02504c7108cc526b14f0ea258c69289e4f0c672932b264a35e47f48af11922512c6b38e8519ca516c9978f8d27a640fc79b92f928ba3ea27f4cfc51f1a4cbc1b388830b1e321c6038c25192e512c6678ccb1bd6510c9138ea91f9246941278dd5023e)) (q (ReplayFast.packedGroup 6 0x4a6a6c5cf9b1d55465e8cb8ce526564c946bc944f1b16512c8cb8c911f7e1fdc98787f7289632746488f0526922e5ca27932b264a339472d940b08d615e47d892fb181251044698f37242a4d42987d32f27a63cdca1790249b173f147c6932f1b164ff6235857920754d5672f93cca32f512c9bd9349232e359c7428b9726aa512c9bd934919ca4cac9928d79289e359c7428fbf27fa163c7e293971e6e4a6c7d48bbd27e2321c441930f1f621dcc3f48c09184a460c2f493e1274a504c8ae89b10a323f247c0853319864cda9aad32f1f1a4f4c7e28f370fee4a6c7d4933520313a6e72f91eca32f512c8cb8c9d19223c149a492ab232e399c672932b264a35e474d8fc51f1a362c99752ab9c9e3274a258b97035e0aa4097941325564d549959325286605446488c9d28964cac9928ce528c63cdc9a98fb0a8673f147d853559a724cbaa31d44b1ace49cc96c93bb27aa518c99c4d8ba89632746488f052692359c9cb8f3725b22e546688ccb1b162c749aa8f092672093c7a3813b1d321fbc849909b13fe1494a19903a9b1732449cb8f371f7e50bc8124e9b8fee512c8cb8c911cce3efc72d932f27a63cdca1790249cb7512c64e8c911e0a4d245cb87f7289e4cac9928ce51cb64d4c90a93b91f6230249a893a30962504c70c8f7d1e923a6c8fc4e5b99221fdc7df8f37285e409274dccab1ac14ee65dc93c0a32f465ca25937b26924cac9928ce5277248948cb53b9a5363cdc9a981af1f614896a25937b26920aa4a098c87035e34e499788831f4a37ac9b0d24106b5465ea25937b2692399ca278d671d0a3efc672919728964dec9a48ce526564c946bc944f1ace3a147df93fd0b1e3f149cb8fb11e6e4a6c7d493e1274a504c9b08cc327563e028cbd32f1f1a4f4c79b929b1f52321c9d58f811c2e330c7e08d39001a1ee45aa8c8f232e364c6a891ed1bd648949208f4f08be1e3c73e53eb9c2e4faa9b0c883190e2ef4733944f199e332ca089337058214cc4638fc91a061e3c73953a597662ec49d153e197662ec4a2589df2746504a6b5d041200d4ff6672932b264a512c9bd9349274e359c3fb93fd0fee3394995932528964dec9a48bbd261e35ac79b93531f6230249f053fda5363b4c79b93531f6230249fe8ed7274a476a987d44b26f64d249878b9726694c3ea259018a6f74e9c86e937b27a150067cd800ca76b36dc6da9112a8634e9c5d493b52861516e6f29148a7233f149c88e7ca6ab512c72c85e3228e369499c53df99a63354864546591761f84823544fa89e512c634932b1ace3efc6718cdf28ca305461b8c3b256e4044800903d1f1a4ea479b87a91f8a403496c929b15e243849ea823d2672198c9ef9465256e3e347e287f7289e404479b929b1ace4b64a25903d1e0a31a49aa944b28ca4adc9d4900d21c208f4331903d1f1a3f146b3944f20223cdc96c93d526724a6c634945b2802396412792a8a8032fe45ce8af11f7e3ca46688ccb221236a46dc824f24ca3bac78181a31d32178c7a35355a6aa4d2472782a9025e504ca0092aaa7bf3d7c9bc8da91b7240947df8f2917f23524932928b1dd63884805815d11ea144c7a49096a85714948575465a89e512c634932b264a359c7df8ce51af25194a159465289e512c6348d6715e2299c9ef8c07112e1a24908930f1b724de496c8f3726c24f029efcce526564c94a2593df26a63ec29efd3df204a3efaa15c58f21ce4e5c9ae8f3725b24a6c5658c9d2856393c23d9413204a2e74672932b264a35e4a258cd1199651342a49191228e370c6d48da526ea4ce47398e2f13964ee474d90a0a8572b2c672932b264a35e49cb935d21ce163c7df942b193a2b2c5ce944b19a2332c2a4917f2322451c3818dc31b52369482a90572672396c19b8e571b2e0dec9ba8d8b1ce61bd47178e99214150ae812944d973a2fe4908920f1b7636e40938d37221640ac9bacc2b22554f7e578946519ca4cac9928d79289e512c6348fbf1e522fe49ef8baf26f24f546a48da91b7248447c3926526ea17d49458f37253632747108f7726724034805815d21c2144c11e8f490cc6425c47a8eeaa7bf512c672932b264a513c6b392d91e6e4d4c7d85215976e4f02a32cce526564c946bc944f2896333466794651c9e48547e293971f1a3cdc99791e52536437464e8fb1133a06bc9559349153e054486281ab1d3e4e5c79b91e521ba06bc9a48e4f190a430a7f4d17f2219485690a944b28ca3fa40d7899d18d2301c6128af11c9e339499593251af24f7c79b93d3265e51345d793a12422483c95f812727cd513679b8af1289e512c9d38b431ace33346678ed723c24d24a268c9d25562a7c0a890c503563a7c64290c2a7bf512ca328fe91052504c4ce8c690fee393ca278d6719ca4b6494d9441193a4aac54f93df27aa512c64e9339199a333c0a88433218a0a9c7e793b8a7bf4cbc7c693df207d485690a8ed31f095136a27944b18d21ce421e8f5b274e4a1c8ed93a126ed3fa67f48ce526564c94a25944d1e6e4d4c7d8544da89631a457887f728ca393ca278d6719ca49cc8f292d9253643749ea8c9d28ba4ce47bb944d269250ac0979413255650049978f8d207e36749e293b91e9e51ac1ad4fe9a6da3fa290ad44f28963efc94d945d204951ae74c900aa8033274a2593d5267210cc0a88fab1cb2) (ReplayFast.packedGroup 6 0x4db67df902527b2393c8cb944b2656338c66f8bfd06ce1df499792c51f1a1f847e28959281a4d0a9ecd19728964f642a894129cdb3df491853d9a8964cac9928fbf19ca4f648cb8c851cd94f667d88d8127b240926a2cc29257939b6672932b264a512c73693531f6139b669c8e6d1d2a324499593251ace3efc79b92d917562eb44ff8fb11f8a05d49bc8da91b72368c1308d451f022fdc95a8d769a8b513c70c8e95232e331c6648df1194e42f46548caf1aa6351475852b5a656338c66f8713256939b6a258ce51cda4db46c093d91d2a3274a258d6719223cdc96c8e6d1f8a4f5499c8ded12b2513c70c8e4f1a724f849978b55049e364c841536da6da3a52736d32b1f624c929cfd32b19c6337c72783670efa154499792c528263e3469c87e11f8a2ff44ac940d20023d7a74ad44b1d2a4e7c94d8f3727a639b49978ce526a64cac99286891f6148967a490309cdb33949959325273e4a6c79b944b26a63a54727944f232e331c7d88829282623346428ebea73f465c74a8e4f26614efe64b8bb9277d4cc6641944f198e37ac70c93f31ae24fc49988b5f0412490475191b9273d4fce6638eb7200d3a56672932b264a35e46b38e851d2a4e5c79b929b1f524fcc73693f3232e339499593251af23a549cb8f372536359c7428fa90aa23f1499593251f6237ac8cb8c832896504c91287b90cda4902736ce5d232e320ca278cc72896319c6f58e191cda3f1499593251f62465c641944f198e48940068e8b1ae139b6a098e6d1ae21cbc5af820924823a8c8dc9007273f3bf468f905aa3034cac6718cdf02824ad2912d44f1c32163c8cb8cc719ca4cac9928d79200e3bf473393311b363f2436f922515661bbc381918123062e367998c571dcd4fce672932b264a35e474a93971e6e4a6c7e28f8d265e4fcc1b39196a7e7513c7c6932f27e2465c6418cc7200e00347458d709d2b512c672932b264a35e474a93f30e7210f47ad928725363cdc9e993531f6250047698f84a80330944ac932b19c6337c5fe8e5b27ce1ca495d91d31bc63cba9f9d3f3001a465c6419401289e331c7458d70a883376c88953f3a802513c8cb8cc719064fcaa00d44b2032465c6418e9512b2513c663866d0efa1544962941328623cdc994d3290f7237ac9205329992e299ca27944b1ace3a147d483071bd6386480390a51dfa399c2899328a8634cac9928ce527a64d4c7d88c2517fa1f84a1884eca557333c665845f1a06231a9f9d44f200e513c6678ccb1bd6386477e8ef71a3a347c9f988c6a6533bdc8389329255550be6eb88371aee12941304e9592b205d4a279197198e339499593251af2512c74a929b1da63cdc9e99353265e3e1464283671f623094821942f001a3a2c6b8542f97fa3cdca27932b19c6337c7e08dc71c2e383c6c28f43147a51847e35431a656338c66f81412569410e5fe932b19c6337c733876508d615e42f4937f13624ad274ad44b20323a5400687b91d16465c641944f198e37ac920866d1ae13a568cb8c83177a513c6638e9512b24f8274acf8d265e0d9c9f8888323fe3f0474a92fd20854d464de91f4a08738048218ef69e0b4cac6728ce319be399ca059331265e3d3c69c8c2517fa17a44d89342a6f7386c7a753e199ca40fca279197198e38648038efd1cce502c73c932f1a7230945fe930ea32f512c9e8919727c2288c9a453d1a1ba4f449bd91e5175e4f0479b5465a2b22fec3f094651f86220481553e1a8964f8464e8c911e0a4d248cb8ce526564c946bc8d671f7e2e5c9a887f70ee61fa458e8fc521ce4e5c8c18f3725b22b2c8a38dc3204a3ec45fd8c25266e396ca185351a7c23244672932b264a35e47df935128964f8464e8c911e0a4d245cb8ce526564c94263942f26a648549dc8fb11812413c5c0826116fe4a849e0542fa7c232447df8f37285e40929a8d3971e6e50bc8125431a29240aa9f0d44b26f64d248cb8ce526564c946bc944f1ace3a147df8ccd19964f84a25937b26922e5c672932b264a35e4a18895914ce131c3fb944b26f64d245cb9197289e4cac9928ce5192e3b4c9a88e6728023cdc9a98c551f6251046048c250bd2413c72f8b8d17024e8c130941316fe0d3c9508f431eee330c9cd8e571b3a14b482b5401a8964dec9a48d671d0a3ea4a2587f7172e4cd480c5431a53650c47698f84a7c3163c7e290e7272e3cdc94d8fa9192e3ec46048c25274a1dcc3f4918b230602949f09413266e17a472f915d136214647e48f811c36330ca00944b1cae18e482b852d267150069988fc1280230946438c97289e512c33689ff28224e7c7058def24624ce4739852d080650caa00d40121014cde2cb9336a86737947745337880640aa9d2cb9728964cd480c53e197662ec49d1539fa89e49043dc9006a58b1ce421e92c4a6a33b4c4ac87f7172e512c672932b264a35e4a2793511e6e4d4c62a94411f623024612904f171a2e049d1826128260d3c7a18cc3273e3f029a8c7f7172e512c6b38e851f524cd480c539f801a323c8f68e5f131e4e7aa20ce19289d50c6a25937b26924e9c6b3929b1e6e4e5c3fb9431266a4b4272dc597261f10e408c52ab8be24ce2912c6ef145a41c262acc9718a9465ea259197244a32746488f0525564d22912d44b26f64d248cb932b264a33940d792251f624d4c79b5225a44a)))) (q (q (q (ReplayFast.packedGroup 6 0x315662a93d1274a3efc6718c6719be13a44448c69265e33247c693a91f8a40344ac90e1047a198c7618f372536321c6f58e191a72309460481af2652504c9d58f811be2330c6c593a509d231a49d4900d21c208f43318ec31f7e4f4479b929b27563e04661932928263be480c4d8ba79a397c4c785e91cce3f0400687b916aa469464791a91b16364c9558d511396354c83192931e2931568ed8fa91e6e40446bc93d326a64e5c9978959072a15b44068c691dae38646438deb1da63ec46128c0918aa3a54920866d08be3bdc77e800d16aa3e6c6c993d92532504c3978d75273a501672f85e898ab3b4c79b8c55277e330c7a18249069e098274ac7b90f96386479b8ce526564c948088d79272e25649e990071cce17a472f8e9523da3d0a6bed3d91e6d503e4418c871bd6489c4ef88cd1b15465e73385e8a6634e946b38e851fda3b4c998919726623fb47c6903d26d63b4c9d293a71ace3a146728c6d18d634e461281af281e4cc47f6903d1b1e10f47ad8f8d26d64e946368c6b09d24ca46be8ec325fe198c11e8f9d280a277c672940b190e220c6685405994612c47d24d7da74a13a46be8fbf19c6337c79b91e52536437464388831bd64eac9208f8103461f2c1ad881b1c3a3e9494c8f9d06aa08f481c8ff3198647b2a07d1db1f523cdca078fed26d63cdc7618663047a302481e8d8f087a3d6c7c68ed319ca40fc64388831bd649041ad94051cce4be49fb92fea80b3fb481e8d8f087a3d6c7c68fc512b2333466594050bd23e7472f89df119a4202a07ced721e22eac5d684631d464bfca058e19200e330c7a182491a9a09828cbd33d11123ea469c943f1f094e6e397939a99a339744668deb1d514cc67f68ed3269243748f293311fda4dac9a490dd23ca3cdc7618663047a43849d38b4323b62ea48f08c871bd640f46c7843d1f1a3f146728e5d110634e491490a51fee0b046688fb9232e3fb49a490dd23ca3cdc7618663047a438481e8d8f087a34e47ad8ed313be3e74a078f84a32f4aac73e94211e9e505ca215331a67a34e4a1f8f849ddb2ca480a4f058e264cfa77cd3a509d231a470c888927a2393c9958fbf19c6337c7c693a91f8a40344ac90e1047a4eac3318ec31e6e3e0494d8ef9200e4fc49a28f049df300345aa8c8f1b2647b44839298a5033abc5aa8fc0a7b3359c9a68ed717562eb49d1534da77e31549d14b87970e414aa25c8b5289f30a491d4cd199a2332c088824f1e8d4ca65d99328a7933344665824f21064f247a3532997624e8a9b6c35122114e969d28c8526da4adc7c68fc51ace404479b932919224b649ea944f198e512c9d4934d27b24db48088fbf274a513c6639329269a321470c92b7207a512c7c68fc51ace3cdc64892d927aa4ce46f692811f0234e48128bfd184a2eb45d5895902ea1ea461d8c37105250bc996928b1cce3be29a6d36d256e40f4a258f8d1f8a359c8088f372652324496c93d5267237b4a278e19274a331c69c83d70f52338c8008c3b186e30bc60a8c2d2656337c1b385510cda3d7ca0993791b724d34805815d1c56144c7768f4926614d36945939d0dde4192998ccab212d4ca69b690111e6e4a6c994933127494ca69d2936d20223cdc94d8c83289e331c95b8f8d1f8a338c8008c1528964cac66f8e4f06ce1df42a8866d1ebe4b149949412a74b4db495b8d391f1a3f143fb90111e6e4794a2593d126924e94648934ca74b4db48088f371ace3a147d4929b256e34e47c68fc50fee06bc9d24e95a656338c66f9460a6db4db474a944f232e331ca258ce318ce337c70c8c851ece513c8cb8e9526da321499b8c251da6331c672932b264a35e4a258ccd199e20a49dd93d3272e51748c089591f0a50c45fe92c509da2a7c7308ea721814eeea2791971d2a4db46428e19266e324464e8cc719ca4cac9928d792896359c7df8f37204a4b645fe8bab175a2e749dd8f811e462564541808d0b1e3c247fa9339285e37b47e4815d201626a42898e8b1e92370c8604f23a66e3efc6b38e9519223cdc96c93bb1f021234a27919726da40945fe8829184a331ca258ccd199e13b49968e610fc2399c9628f23200d3d9ea098ebf1ae21cbc3e08015041245847e7919b1d463d9c73d90bb0d063c547964dc39952425a791ca9f1e454eeea2791971d2a4db46428e19193a331c672932b264a35e4664944b1be24a046b88ded0412329c99c8ea31a064f5477e903aa66f4cac9928ce528964cdc9a98fb0a66f4cac9929337232e32149dd8d671d2a324479b92d9193a512c9398f7726da513c6638fbf26f24f546d48e1925023e049ec8d671d2a324479b92d917562eb49dd93791b4609847df90251b7205d45fb8d771a724ad299bcfc51f614f669ec9412a503338c6339280a7773394995932528964eec9a98fb0a7c346b492ecbdd24b94f666ce8ebea7774cac99293bb1f8a3ec29ddce95193a512c6b38c911e6e4b649ea9339173a49cc8cb8d39265e4eec12792a8a5033cb49408d70a6db465ca25936d0aa2504a9b6d44b26da465c672932b264a35e49cb89591d2a51747278ed30efa4b14a188f84a6db3efc8128d671d2a324479b92d926da2b2c5ce927327b23094727919728961df496287e127c21ba45419183239e4cdc8a3870320aa370c440912720554f865fe9273184a396c7e1940d1ce9) (ReplayFast.packedGroup 6 0x395c6d18f39207a3ddc70c94d51aa553866c394c329c252145788dfb1bfa384c7878ca7081a340c959920ca9c353546a952b9a3ce37c470e91ed1aa6397c7018ded1ed6530c7c68ca710a200445fa8d031fc2362c69c8e731d922ff473c92f7105240ba6cbd4c3290a3e3469c94df207e3e546828d0f1a163e7c9bf8e211aa63c4c1c954dfa90a2bc473c92f91cd553566f68f6b1f1a214425280111b161cbc97b54d3a04637346e88f0f1b0e1a0c75854dd9e7240f47bb900d21c22de47908d5ca9973ce481e8f77201a43845bc8edf20463b4479491e31d0a4b246b78ee1278a35a4a658f9729ba3ce481e8f77201a43848118ed11e52478c9e28d691d0a3b84a658f97298637ac7d9948515e22fdca698cbb198e361c4ca8dd1241a535495954d397ee3ce481e8f77201a43848118ed11e52478c9e28d691d0a3b84a658f97298637ac7d9948515e2534c79c903d1eee40348708b791dbe3b4479491e31d0a4b246b78c871bd63574a6384a525ed534e6c389951ba2482c9068bc91cce3824a698f39207a3ddc80690e116f23b7c7688f2923c63a149648c871bd63574a6f8f39207a3ddc80690e116f23b7c7688f2923c63a149648d6f290a1d2c75080151b26354c8418afd0eaa1cbc6cb8f0f26fe211c95c54df894a4bdaa6ed3371be2387466294cea5674acca6d8d38a56730dc95954db84464be473954d99bd6489c9208e8b0346430ca6bcc6f1aa553567338c871886117c69c922b023e24847c58e272515534e710937f0372009c9b954d194fa5142704cc871a06117ca31922b1c123e2aa65cf39207a3ddc80690e120463b4479491e31f6652145bc8edf1d0a4b246ae8b9b0fee532c99b94d11986361c2749335035e34e2a68cf39207a3ddc80690e116f23b7c8118ed11e52478c74292c91ade532c99b8e1d1be24f146b494cf990e37ac7119463299a01348bd90ff27c2370aa66cdeb245649047ea81a31dab3b5463a8d52a867321c6f5866d13fe489c92e9432a8c7321c711845f28c6497491354cb9da23ca479c903d1eee40348708b791dbe478c74292c9069e3572a64ca7d02ba5142a63ce1928e23a843e0801522c6364c8fe94c58eaa354a798c4e92669459e5af8e990f82459c8538f31213d530e3d48f8ca983385c8f754bf96be329c70392409ceb2ff481d895927ba162c2f48ee71846308421c8e74a9733734a5c54339c4637ac6439432a97b138ca23543b9bd650eaa5dcbf9207a345c7a6900924ca3e3c9c38fb10fc2503480c54b9947a3f1aa5bd05b0e5e263c7f88c77211552d667c90aca9670a2c18892eca96313a423192eca95f2224406914aa91f34546888fcb986e30ec7e59037a1c6305481b8f8f291d52b6444880d25d952ae68a8d11207652a67a690091a2e4ea47c78d7924cb305480c5329881a4ca493254a7a19a37246f38f2f1a021b5c0158f7ea94b3f4484e54a39cae403421e83a30be2475c7dc8afd1bda42527edcde11fb55286643888328a1527e7518efca8a337aca289228a93b1ce421e8f5b29363ddc64f8ca11aba4b24a4c8f610cc54b269648b751db9526e9358f371d863d8433154999d0a52545d78ba91d863ddc79b8c9d1f51525e9069191247d5256a4a8f77176a3b0c79b9270a92b325c79f92d8a923524c9818c9b19325242a49cc95192652469648d6ea91f336c797548d9eca3ed494b548ba8ee3ee2938d2711d0952269988f771db63a0aa43cc2d186645325f4cc850aa22fa479a54859f8a3e32a41cb3923de3bfc7bf5481985a30cc6e254259ae23cb4a128b5ea8ff154470b8f2ca5d310cc974547d9a06416aa3dd1c111b951e670b8e8ca8ef321c6f78a7d248151d6670903721c551bea3790bca8e732141b38d70a8e33214750946f9d163864a36c00d1cf53dee73980271f91519e29484a521ad3a862a88d70a8d3272c17d9004a54f4a9c0fe8d96a78f340436b8d72a8d717e463b9084a54f10345fc920b254e15246d991451a7945464ee817122a2451483d8db31a794f165d490232775518e643845f1a0650ce660922aa48b36bc9224dc39a0a342c87b4cd1990e220c4ef8cd0a55b4ab49d54f239db64eaa753ce85255a478a9ddcedb1f654cde76891e6a4432ac49104f679642435a9fbcded049e420a9ecc1b91b354a4e6e592649df342641a5909aa033402433991d319b63d7a6c5cfc505d21ea47ec8d3d1fc237847ff8d0f1e9d4d366168c332231465e0dc8e78a757478c6b453f19c3a3a329e7d20b26531f3c90652c9a5923b726becd591b2a42f262ad0231dc23e5c7428ed11e52478a7cbd2c91f2d4cc676d929ea68b408c76853c99bda4f22995d32b19c6337c9a25343a656338c66f814126854e9e9d293a726564c946b38e8519ca3334665933127a24d2462a933127a24d249d293a726564c946b38e8519ca35f499893d126924e94995932519ca13a47698c6926524f449a493a509d231a47df93cf190e220c9f88e191bd649043dc8fc119864eac7c05329a5363cdc70c901126a635e47d89397184a30240d789592652504c9d589df1f4a3d0c2588cc3279a3df472f91971f8135f68ed8fa91e6e40449a98d791f624e5c6128c09035e25646be940f269a504a6beced71da62eac5d6846318d238646be941313be35347d28261096209247be8f4319864f348038e5f232d)) (q (ReplayFast.packedGroup 6 0x399c4669029219e309408c87e11dd9314e8068f4d291e345c6888cd719aa334c39c8c53211e52aaa87cff329624ddca2c9028aa17542c70e8ca10e7210f47ad8f610cc6526464f92c91ade345c66a8cd316da3e5c5cd8cc329d23f6c99a864d111252ac46689df219d542e7f994b1266a06bc814550da53e3ca46098c0d1822543472b950b2545543670e95070a924a4c7758755036642548b58a10aa173da4a84cf41113d541e8a091450ae24334a538c291b663724a81802b1e5d5416870900d0e7210f47ad8f610cc63e746f58c931c463d3476192a5253e30346088b1d228a0d3c7c095050022369c8668f691b6637246f38e571e5e00aca8194a6aa0b3d6c7ce90e11b1a3ee2a81ce1d1be23bfc7a4917d23e2425447b9252a1b738745b6900d0e7210f47ad8f610cc65264a498c0d1822330c6c68fb900223da472b92991fb624226c6ce1d206251dc0d154e3875217d4815508f93be23348484c53a31602942968c53255e475c57e908ea55f1384514906ea167233484854e99e9a438ca4791d51a2e06bc8145035a1c23ee47ad90351f39533e6618e1d1a2e3f6c4849030a9eb408ca7b8b791dbe539c9648d5d16da3e5c5bc8edf29ce4b246ae9023255a40849988f771e3235bc95994f51c3240845bc8edf259235746b7834f266e37c466194cea9eb361c1a793371c3a1c9c5be92f729ea4ab45bf93310ee61fa458e806722fe471c738914522a62fec6f58e231c72265427494ed25264ddc6dd8dd51e1e399c66894e91cb229f47b590b31fb24abc1d48c40a9d306cc3aa8e671c3a3c647e2858f29d232eca7181b31cce24241c98c8f236246cc7d091f123f6263c6a18f551bf23aec1d485f51f16123c05c8839116e363486d8724a9c7538c84a54f5a9de53cca7a8b9b266a3ecc7688f28aa0312c48428fb529ff00ac87c54fd9446413a7edcc8f1f4247bc01591ae98a7462c0528b1d228a395c3978d3d18a63f847ed54fb9cf651160068b55191e3e848f7802b23413b366438deb14fa511476654f982d60d8c9268bf0a9ef3b4478654d1990e5342a7ac4e91f663b4479454f3944606bc7e290091f623e3aa78cfa11ea9538e72b872f1f92367478c8d3d204e14b4618900928b2538c87254e99be247cc1ea8eff1b8641248b18d0329d248c2a77c8cd294153b65fd899529d713a490554e9a3f637e46a154d19ed63674a6854e7a0463a9aa71cfb128ea40a26e1ceaf191e370c88054dba0463a9aa69c7cb1d5e323c6e1913d1a06533689b92b997ba48b2a65cda31cae367439788510022362a959cf39207a3ddc80690e120463b4478692b31e7240f47bb900d21c2532c8118ed11e52478c7428ee11dbe4b2495c8f9716f235bc2808c851a2653349598f39207a3ddc80690e12996408c7688f2923c63a147708edf2592521495c8f9716f2357464893ab1b46302c4ac8af102ea2e6c6d594c31a26343471c8bf71f1a534c6638d871a723744612934d2226357ca6d86ad1f3e48349c88f4f15ea269c7b58e211f8e046472f848d1c9e39fc97b54d3a01a43845bc8edf20463b4479491e31d0a4b246b78501190a357464893ab1b46302ca4282e91b56344c85e8d7d0412395c75194d3269a357c35694e31f1a38847a78f9f1a71538e93f8ded1ed600447f054cda3ce37c470e8cc527e249fc85e89191c0649de3e092831d0d4ae679c903d1eee40348708f2919224eac5bc92b91ab94ace79c903d1eee40348708b791dbe532c8118ed11e52478c74292c91ade3b8468993c51ad2388c6f58c8725664cdc6f88e1d24ee3ce481e8f77201a43848118ed11e1a3ce481e8f77201a438481192b3266e3b447948fb3290a1fdc5bc8edf23c63a149648d5d173653346618d8709d24cd40d78d38a99b2fec79c903d1eee40348708b791dbe532c8118ed11e52478c74292c91ade4acc99b8e1d1be24f146b48c871bd6388c7d9948515e2533402693e1121200346a994e10eaa361ca718f0ea4ef3e5c6628f45299a246493b804d22f643e2a72c12f0a3a413aa71c4e925254ace79c903d1eee403487094cb20463b4479491e3278a35a47428ee125663b447948f39207a3ddc80690e116f23b7c8f18e8525920d3c6ae52b39f2e5354786900d21c2408c5bc8edf1da23ca48f18e85259235745be8d87201a43845bc8edf1da23ca48f18e85259235746d5948517ee37647d98dd115e2265490694c31a1a4d34a6d8d38a9ab37ac6638f9529c1531670994c4a9c3386477e4f95990e00343dc8e8b2482365e3368d70a9973ce481e8f77201a43848118ed129963c3295ccf39207a3ddc80690e11e41537672b872f1a7a37849bf54cb9e7240f47bb900d21c22de476f90231da23ca48f18e85259235746d58d6f1dc25214174842f299632442b193ab1816368ca6e8f97190a140495c8cb5196e331466391e71b0e37449a68d971bda3dac4288011094a4bdc2a890c3002a364c6ac8e570e5e3f846c58f9529be3ec295cd4cb1e7240f47bb900d21c2408c7688f2923c63a1477094851dbe4b245bc8d6f0ac632449d594dd1f2e14046428d5d1b46256417490bd1afa005472b8d931d5e4ae479c903d1eee40348708b791dbe408c7688f2923c63a149648d6f29963b842b18c91275653747cb8501190a42f41048ea3002a364c6be8e571aba368c5fb94d329c2) (ReplayFast.packedGroup 6 0x548c870900d291e515c39c843d1eb63d843318f771d063b0c812532d984a20a499654bf8e5e3c047f890f918ee1a5c842548f9e9a30fca478f76a8af53d45b6952321c2403439c843d1eb63d8433194992a563d348719457187230f494f90e7250e3b0c8ea9475190637ac8ee8fdd08be489c92090a51d1614bca9b8f81094a3e742a894bf218631bc97754bf88be340c64194bf0aa253647008e212a59515ea9190e1201a1ce421e8f5b1ec2198ca4c8b6d2a56319496494f51eee334c66a8e831d86515c64283671d663e04a9a84a525ed515ea9190e1201a3ddc64b8d690e7210f47ad8f610cc63b0c79b8fa91a2e3d3487191d523ba344481d8e8319b2335c66a8cd329ea2db4a4c952b291252aca2b952321c240347bb8739087a3d6c7b086631d863a0c68b94f516da5264a958cc9198e411ca7a952321c240347bb8739087a3d6c7b0866316da5264a9594c7094a4bda823d5331f01515e7f98bf9296654749bb816b06c645fc8ac91cf0e063214a2b904721861f045af80151d4a3a646c993d721c2392481a852d2a36543a9ebd2f708f612949eb8f811c3a528aa9bcdf1198a518aa9ac8cd212219342a58e8b1e92430c637950aaa673214a9954c7990a331c70c8cc91a2e3444a6394710aa23a849f98e071bee1f041048e9f250641248b191b921f247f4039905b0eaa22a48565533aa0a544463890bcaa63382c91854bf998e320c7118ea108be340ca5f552f80564a5aa96d05f246154ae39c843d1eb6524c9438f77193e3284a94d2c91add549e3949374a9ff3cd400a8e9f1d5e3bcc0de94fea8af393c3be9015205230949cc55119c2e33246f887c1002a4a0c7578e87123247caa87d50f2029411e719832b202a182c183951b149e1ca482381611fb94a9e6ba9072aa47548c81194f6a2a353e49085525a012314c9735523a9ea2de476f94e7259235bc81193312a46408c9568deb29ea320c5bc8edf29ce4b246b7902126623ddc9599515266e2dfc5be9525196a331c6c385511ba245449569515266e37442a88bf719064cc47bb8c6f06564bbc81991b31c02384c7668f0f1ed64a9c72c845f1e322dbc5b695111f964ca4305816b22fe538c381915b0622515a953cdeb244e49047cd81a31c263c3c6e88bf71e324a9c2969510a2a3430c5af8015248251dc6c98fcf1cb2220c1c28f6b298a3c3c20692a722a15496a7a902326622de476f94e7259235bc8108f77255a545499b8b7d16fe37ac64195171b0e37442a894e9002a364ca628f0f081a5462a91d2f728f633142529336aa430e14843551f984a1a242f4851922b954761d485f51fb949e661286890231546e3059456a8f7408c9568c8328f637ac641951b24f237f4a19551b8cda4c9aa3dd4e924474ab46f58b5f2482388c02684a5266e37c465351b59bd638648da8e191bd6320c93c866d264d46d6a7480151b263abc6a98c751cde129499b52799bd6320c6378d5324f2068a8d9cc7118e631bc2a88deb1906388c6a994d91212068c1c9838508be3e6c8d891b3236a35d484391fb0a722c4c91190ab248a44e4682913ca44733c491152a7a54e3ecc7688f28a54f388451e840d1ba22fdc78c858f254e0c445e4900924ca314c7c78d791b363f240dc8ac3241a51ec6a352a7947a10346e88bf71c923ddc905836323963f1c72f946b1fe2395c58992a71b3954666f58b5f2482396400a8fcf1b26388c026838514fa3dac8a88dfd194d454651e8bf71bd6354c94c8e3718ee395c6ba8e5f22a252e2a8bcdeb1c321544a7487c1002a08248b18d931d4653148fe8e7aaa2b320c7118df1198a3874a1994d91d42544e0268ca6aa233f14804926518a63e3c6bc8fb11b3630947de899d0fc239ac74e8118a5df37aca85888325dd53ee70b94fa9ddb1a242f4522d8f963abc916913698a733847aa550d99065432a74cc851ae1533e0d98e1123e5436e7cd9084aa0b385c6f88cc724ea3cb475789ff257243d276dd0171db63ecaa86ccc71c2e51fc75081b30f8208248b18ea329e747f473d54f5a9ea53cca7a8bad17521ce421e8f5b1f663d84331950d21c24034a4c8ec32a0a3e5aa86d3c529e953ce9e290e1293a4032a82c34f1a9a38747c05225a44a144aa87c13f21893bbe09f8eeeaa1723347f854f5a9ea4384806949d29ea43848068739087a3d6c5b68f610cc652647cb950b2a1e1c9c8708739087a3d6c7b086631d864a1c94f8f9d2a0a0d3c7c08739087a40347a692a516da3d6c7b086632932524c5fd8b7d16fe38746f58c931c462e6ca4494ef29e64024a868df11bd640347a690e728ea30fc61e8c391736330c86d94630da23f748e692a123bd54367f9856d209e38cc45d9015027e54346c68fb8aa1f198c7619025253d542e5b694f521c2403439c843d1eb63d8433194991f2e3ddc64b8e831ad23b0c79b8fa9069e1c9c5bf8b7d1f023e74812900d1eee3d34871948f23aa1ce421e8f5b1ec2198c7618f372932344481d8d17192e2db47cb8b9b2912542c8068f771e9a438ca4791d50e7210f47ad8f610cc63b0c79b94991a2240ec68b8c9716da3e5ca4487730fd245fca8787e923062db48068739087a3d6c7b0866329323e5c5fd8e1d1e9a438ca4791d51942327c9648d6f1a2240ec68b8cd519a6330ca6794e91fb63ee400680970c9a314c4448fc12956))) (q (q (ReplayFast.packedGroup 6 0x53eaa2bccc71c1e515c6b850379f6240daa5bc465296d418ea3b81a31d9a38048184e539f1e529aa95d52b1ca61ce421e8f5b1ec2198c8318e831d864092831cf77253e3b0c81254ff8aa253faa95c739087a3d6c7b086631ca652645b6952b18ca4b24a44902320c6351ca698e831e52345c66b8cd31c3a33146f890e129123d34331952d12b22bc49598739087a3d6c6428eb32a663fcc5fc927b1c3a33146f881b31cde1f2c1ea8eff1d5e323c824916309621ecc48492b8a4f73bac6e5932924f63e74a5d80151d5e39bc48c8c7523424a0c7018d931aa552ee39c843d29d249a472794bb202949ee6428cc51d423a44a7854d39c3a33146f88739087a3d6c7bb92871c46320c6f594d3286631d493d94e8a9a737c4a698d509beb2ce4518913aa573005474c8755190a4ae48fd8d43215637e46fa8df7226e42544ff8d010eba3cd489d90a718e633c4454847d254d351e7298739087a3d6c7b086632912408c6a392b32a5a1ce421e8f5b1ec2394c8318b6d0cc65264a959489204643847a684c715e205d47248c850aa2531c5b68663293254aca448f4d1736325c7bb929f1d863ca47c08bf718a6331ca8b4c539fe637446298deb192e15446428c651c2653144848e8b29d2430c65a91b298a73baca5c840d26522dfc9068e6719a240246298f8f1b023ec41fb92a0a98f4a1c7bb8cd319aa335c6888d171d0654d476194c71e6e3e047f9904729664994a549009270e3e3c81a85510ce600446e1937f0e5e3c047af8c29257a14647d850359f7240d49128ded05f626a47009167234a53a465d8faea08f2fdc39c843d1eb64a1c7bb8e831e52335c6698af12526439477594631c264f549124d479f3a351c9438f771d063b0c2528f809a8f198c64b8f77253e3b0c2528f809b874064614833f2579548e7a48816a1cb2fdc6e889952415418e729948920462db439c843d1eb63d8433194991f2e418c39c843d1eb63d843318e5329322db47cb9489204654ac7a68b9b2a5a0ba457887f7256643949438f7719a6335466b8d111a2e3a0c7618f37069e3e0470e92250022369c6a68d691f52548c7248e391446085c7ec8dc31a8d548e99a94b11fe6330c7ed94fb12120d84006864d06a647f4803908f0eaa3fc4397905aa0c71c9c7ce54639ad23cfc7d44dc39fb238746618fdb29f624241b0864d23fa423c3aa952529ba3fc2912ce4921c23ee491290349a8f3fcca768dbb1baa4bcaa1ccf4921294396a44902321c23d3439c843d1eb63d8433182e9192e388c6f58c871eee30446068c39187a30fc94f8ec31cf20d3c7c08df11c3a36347dc80111b4e53448668e091212068c7a48dc91bc251447cd94a7227219b41c2845f21ca342c80291dd131e4762704cc0d1822395c4e58edb9ed23ee2a68cc9725323ddc72b8c11181a3da2a3dd335209e3ea46408d68aa2337c42a88c851992331ca888f3518e631c493a83d51dfe3abc25892b921ea34043ae8e87236b06f46ba550d867a422a9cccc2517fa4e62729d00d21c2408ca7b8e53201a43849e2902326622de476f94db259235bc956952d2a1a46d46c3947b1bb236ac6e88b7d2699543680690e120464f149988f1916f23b7ca6d92c91ade4ab45b6952d25663e5ca8687271b0e534497b4e53a01a438481194f71ca640348708edb16f23b7c9e294db259235bc81192ad266254b495991b51b0e51ec9dd8bf926624ab48da8c831c6a37ac78c900d21c2408476f8b6f16da2bc40ba8dd116fa129497b920b241a399c3e78cd118a654947048cb519762dfca1c8e011c42384c7878a3d2972351c5e48dc30095351e733874b1a8e518c28390a524624dfaa1cc551190653648d9845f2872430aa3dd337198a5454a3d92f69b87452c3154e0999063a847049438a77726549dd54639cb23c64174874b1a8e41ec2838c4f1b664bcc73c8f6b1f920444a9251b5998e46d4a8b92f69ca74034870902329ee403487093c529b62db47cb9023255a4cc478c8b791dbe4b246b7952d256654346c394d10e4e4bdaa68cdeb15e21fdc1a793371c3a53bca6884e91f663b4479454d19c3a39245fd8b9b252650d478792e50eaa53140d98909191e2ddc7d08e33209e288c7aa543597f604bca1a550da55a4cc4a868e191bd6388c80690e120423b7c72494d11ca60d3c99b8df11986518c6e18d5123da533c63a898f0056354c0d18393248a418c789550d8e4e4bda76dd00d21c2408ca7b900d21c2536c811952d16da232c7cb8af11db64f14811933101a64bdc5bc8edf29b64b246b792ad2a1a2b2499b4edb9db6361aa96d52d0e7210f47ad8b6d1ec2198ca91904729ea523c80690e1278953d6a7a952317523ecc39c843d1eb63d843318ec32049411e9e290e1201a5264a95552da93a40348708b791dbe539ca8ed2c91ab952ae71e8dd1271153d6632952317523ecc5d78739087a3d6c7b0866329ea4f1476190e1201a52647bb92c919a6335464294ab1d660d9ca9a8f81094a4bdaa55d4f517361ce421e8f5b1ec2548c6d18ba91f663ca476893c521c240345d78f771a2e3c6487191d523ba34443318ec31e6e2ef4a558acb2a3a345ca6392f72a6612947c05533998e3324a99551d9fe652cca8e91470a925132a2bce8f1cf5548e39c843d1eb63d84331952321c24034a4794572a5a4a7c7619024aa5b) (ReplayFast.packedGroup 6 0x3faa77dc72f1df554be6f58b5f002a3a7c9208d931f9e52fc72c8fff1bca4bca972d20b241a1f3ca4e503397f24834994949ca84b364ca6254ffa9ce4a9c80690e1278a408c95694db16da52647cb8c831c462de476f92c91ade4cc46898ac901a64cdc97b8df1198a1544a7f8c711d42544ca125293a90e4514890927789524b8aa7fc551198a37c4a7f8f35123249da993cc83264d50d65e68e4aa9334a9c80690e129ce408c99892b30e4e4bdc80690e1278a408c9568b791dbe536c9648d6f069e4cdca228d871c3a232c5be8b7f0e4e2e6ca77949929ee0ba457887f7286a13a47d98ed11e5150d69dd8c05266e387480690e116f23b7c9648d6f2662344ca1a9293241640cc9728f0f1b7637542c38755036654bc70e8f191446085ca95926525e63d3c7b58d9d131e0bec7dd552fa09e38cc8b590eb07aa3e84a9791f0a9334034870902316f23b7ca6d92c91ade51146c3949929ee40348709023278a4ab45bc8edf29b64b246b794451b0e3f1470e94ef180a4cc478c8b9b28fa4034870902327764f149568e1d29de4cc43b987e922fe483c7388fc51e325274a718ebb206d51f6a9593351f663b44794549989d23ecc7688f28aa57288c0d7952aa93b3f1480495251f7a3ec2a95cfb12011511670e8d1319865114a7052a7a54e54ac870949d201954aea958c9919364a9c6ae92c920463a9a953d52b1932326c64e8739087a3d6c5b68f610cc64a9c870900d291252647bb92c91822303494f8d6f1d8651f47cb8501190a51d41748b7f1db62dfc64285010aa238248ee4edb9f3a12947c08cc51c3a35f493f8e571bda3b6a8eed0c31b2a3562a3acc850a02198c761929f187e30f461c90e1201a3d348718f5b21ce49b4a3a91d523ba3f7481a8b7f201a3d34a3a8c850a0230fc2a885632952430c66380151fe640a46c9950b1ab240243449508a06b3e742528f811be2331465390bca8fb54ac39c843d1eb63d843318c9d254e43848068f771d864a7c8128f2919363264a4c92c91ade303460894891e9a2e6c9598bfb069e1c9c5bf8b7d1f023e7470e856328fa1fdc57882e91c123fc448481a31e92323c7cd91311d323e8481a85631fe23d242a5839323723a8c4848f9b191e387466192751f823ac48f78c791966263c97489df2a42423a974d05b1a1e3f6a81acff3206a40347a692e91f72474ca5350359eaa288c2b6904f286a4a4c71990151dd604fc0d98b76a8fb54ac64d8c990e7210f47ad8f610cc64a9c870900d29324b246b78c9d1eee3b0c2b187271f3a4a7c1a78f8116fe40947a690e329122e6c873947523aa51f4a958b9b0e7210f47ad8f61254e438464d8c990cc64034a4c92c91ade32747bb8ec3253e2dfc1a78f810e4e3e747a68c3f21c64754873947524da158c70e8cc3206a3f6c8148a2312124a847f88b091e823822a3ecff3214e4024511856d28fa50d480a813f0b0e5424a808ff0aa13395c70495092545429ea8589df119a429aa3ed00d1e9a439ca3a926d187e2c748a092a1205148967058d52aa033d24a804fe98bc610cc0a890871fca424281ace19187e30f461c90e321ce51d480491d523ba277c4668ef51fb9545e7168d64a54f408ca7b952b20463b449538c9b1932536c9648d6f2a2e2fe45fb8d8723ce40d4a3c5517a54e3214a9590232a2e3b4464d8c9929b64b246b7850129124acc7f492a72a56408ca8b8c9b1932536c9648d6f2912403499892b3244a4a9ca95902319363264a6d92c91ade4cc425292f7198e321428085511d4200541048d93237251f2912cd87244a158c6428da30a023c647248551218600546c98d592a16395ca658d9d002221449f882e927aa34f41458de720314fc64288011190a154428090c3002a364c6ac872f1cae158ca858dd11b46302c78c8b9b1b564fc468794f10516443c8a394810a924d6c6c88d491e4a477aa78c58f1ba24024a928fb11b363f2461280b7024e3d629f8cdd118163c6481d95250516443c8a38d371e8252042a48fe126b64482912c4a51fd53fa68f38df1198a3fa464d8c9929b64b246b78cc51be232148118da30a024cc478c8b9b0aa23cd400a8ca71b263abca678f0f206a361c6e5840d244a158c70e8d609fd351e46c38fe9217a0054757919b27e238746be927f23da24641aa8e03250640e27f4ccc5190a368c28093311e322e6c9f88e1d24fe37b40d989191ed63c3c4288f551b9610341458fe8a8f333146f88c850a02385ca3c8c53217a246468080150412364c757919b1d4647bc7e090390e8e35627f4cfe924154896912828b1c3a53c2912d20b15e2152481d91471596549281ac501198a32142a88f35041246e475180151d5e364c6f88ca71d92385c93a8fc118ea542c82d54a9990a154428090c3208e329e7128d03194d411e6fe8e0724fd51f62b18e191afa4fcca85927f0e5e381ca3e8c52a8af1a0ca2b51b381de542c6ca94e8a0133e3c8045517aa56408c64893ab1da23ca2629cc851992329c85e54c79bbe48fa953d2a71e423152a92d2652a494a9ea95902319224eac7688f28a14f24240d194bb9f36523295cc56302a2244c466950b027e24247a48f9b0a96421c1c29090aa5754aca73d49d201a43845bc8edf1aba539c964527b9852444a759c9ff032244daa96cbf92525534e57a8fc69a8f331ca3854fb9986)) (q (ReplayFast.packedGroup 6 0x3b8479491e2a69f4d3c9a4534599b640f48e952979a9e3e343394d5ba3a233848005513a78a408c956551996f23b7c6b792c920463a9aa8fd33d265e3ce4a8f92f7105234e2a8fd3d31e6e4f447278b752536393ca3f9349035e34e2a3fcce318ce330c642947f28af35c4a2b87c122c23c525baccc31c2e37c464893a7190635c41048ea31dfa329c77b51eb9986385c92087b91df93e3e60a932b29a24a9a797cf4d203a4a9c66f8f2ea64b3d3499292a71f1e4072998cc9d1e7a325c9654f1996863cf67698f3c9e9b3d3480690e11e324a7694e933096e72dcc5b78b2116ea47aaa9acb791dbe5472a92cd650b8d3f368db80dea7970cf493a81bd279541068208fcca5cf305497351ad9be634048d65285975a2ecc94292709dc33b447b08ff2aa0f422c4f790849ca74744a6886730a3234e283dc8a320f5534678891d12a13336c8004d8d9bda44e2a22cca91fe150ce2928ef89c07380c6a950b399aa334c85952d186220a2c968539398564e4aa31c35521254b966158c4724954f662c78f7b1f9234349ec5009990637ac804528f9906388c7508b5f2482013489b500981de23346b88d95210540a67e48de11ce63dec2549374a4db37949ba552b9d122e9a86fcc8506ce4302704cc851d4151fe642947ea763301c7c393b124214c066e59300a3ab2e5c511880d209d438e5829136a91330249ee904f17ae4152979cfd925e554ce6ea8f872422009c81554ff848a3f42959cebd219152566618e1924ea360e647890920614a9e39c843d1eb64a9c68a8d831eee4a7c7b086631d8640949538d151b063ddc5dc8739087a3d6c5d78f610cc652547618f3729224acca7f8f97253e54cc93f8f80aa6754cc6c192a70e7210f47ad8d151eee526c5d78f610cc652545dc94ff1f2e4acc7618f372922522481190e11e9a438c8ea8d1316fe12947ce856317f21404a3880151b263564a858e0905d2437aa38cc850aa2430aa99cd83254e1ce421e8f5b1a2a3ddc5d78f610cc652545dc94ff1f2e3b0c79b9491253e52246898ff32a66360c9538739087a3d6c68a8f7729362ebc7b08663292a2ee4a7f8f9729123fcc66392b31216408c25294711f3954cea998f80a9ff4acc9538d151b063ddc5dc8739087a3d6ca4d8baf1ec2198ca4a8ec31e6e5244a44902321c22e6c94f8f4d16fe0d3c3938f811f3a158ca7f8ff31c3a438c8ea8d131b0230fc6098c0d214e54ac93684c705d2299c2b892a11c1230a48148fb11fe23e3c80483931e5e15b48db802b251d49b66c0952b187e303460790e724da4024814856d25c94ace9538d151b063ddc5dc8739087a3d6ca4d8baf1ec2198ca4a8ec32912408c94f8bb52566518ca198d830e7210f47ad92a71a2a3ddca4d8f610cc62ed45d7946316fa2dfc5dc94951d863cdca489489204643845cd929f069e1c9c7c08f9d288a3fcc6c68fb91c3a37ac7118c651a2a3ddc7a690e323aa344c6c08c0d18221ce421e94ef2a56542426382e9254253447d88f491ca554266c0952b187e304c6068c11181e439c93692a5201240a42b69509112e541c77054339f2e409468a8f770cc63b0c79b8c831c462ee45d7949529224a7ca448f4d0e7210f4a6a8ff328662fe45be8b7f21c2438c8ea8d131b0230fc61c8c0d182231147ad84a51f3a418c2a88fb92a4a15446418cd111063494a9a5525a1be0ba470490cd1bce3784a92951f20523ec49458f8f2a31549633995251ebe3c0494554339f0237c46628e1d286635c4a8994d8a1bf30fc873926d201240a4a8fcb9b187e1a2444b92a1071210b48c1951ea653372c99452e5a542225c8a08ee189f64152a73d3e10019360e9538d83201a43845bc8edf29ce2efc770900d21c2408c97294f69dc33574964902316423b8486f8bab1ab6435a972d2a7201a438481193311e322de476f94db259235bc5cd8dab16da539c6228d131a1a4acc9728f970a022dfc5be92971b0e158c93f94991ba2129497b9345190a154486180151d3e364c7e78d592a1652fc72b8d9d10a2527417493d51fc234f41458de125165492a4ec58f10a2376478c949d05163c248858d37221e15248a98077290236446a492e323b2477aa4ec58f2a4a52747398c2b1fc237947a09128a68b32449d593451e514a5e95393311a26242ca999499094a351c97b527f8a02344c6f88cc51c3a321474690bd24fe24645af8e0325064a5a972d00d21c2539c6488f2127564d1479455199e023cbaa7fcd13121653ea99bcd9321e5526676891e6a9cf4034870902329ee539c80690e1278a408c95694db16da52647cb8c8316f23b7c9648d6f266e539c953900d21c2408ca6d8b6d29323e5c9e292ad29fe53546c393bb17f237645be8b7f19064cc478c8b791dbe4b246b78dab188a344c68692b30ce612946e892f70aa2418c7b5951919764b9457882e9269a482c9068e670f9e3344a928dc32a5e430c63790331cb20e149798de51bce4a2c77d8f5ea06737ac92090a503460d6ca5f8ff11ffe395c2548fe0a5cb418c7b5855127762fe46ec8c8326623c646d592e5277637646f593311e3236ac5af80152482364c72c8883298a3c3c819816b0a92454c8a2948725c640aa972d0c318de4bbc972816b0a9246448a99292aa3315446f58c831d42546400a94251e1d4cde99b8df1198a5454a198d712446) (ReplayFast.packedGroup 6 0x4ba65908d5d259243548ec8f371e863b0c6eb86631ec21aac80988cd139647447d18de125d2370c85452e99a2a34445168b3326e5370e19f902ca06b23343939012a8f72fec5c98fcb0fee327464b947aa6db20349b65345971a47647cb8727119a404a624d3251a2e40f495391df1af23a0c7c08c4f20592e369928d17207a4a9c8ef9387171a3ec2627cdd71f960f5c68a8d111bbe0cfc8549067189e39e47398c4916fe48ea6c6ce311b192e3699292a7207a19cc5c691d1268a328481a8f3723b22dcc64f8edd1aba370c68b91df1af23f2c4ac8c2525d22ff4a5484ed105240b46128fcb2042345468883e925864af49bf85330fba4162974d035204a3a0aa54d325184a345c81e91df1af23f2c68a8d11087240b473c83e91ce6378c91d4b8da64a40d49a28d17207a4a9c8ef8d791d06345468893dd0d1240945fe8fcb12b240f42f48c2120594d1681a903d254e19cc9a293251a2a344468b903d254e477c6bc8e7126fe0d546e15345a3a24c9468b903d23be35e480e8fcb12b219cc7418d151a224094612868917fa4d1472d8f271cf230745c68e729fbb14648164b8d8e524aea738c9b1205951d60a0902ca06b40f4953902d264a40f476186631ec240d4a3a8fa31a2e4a9c8ef93871f62370c72b8d79203a3f2c17486731a2a34446108de723a652048098b5b258648ec6a4937f0a3214cc8e88e712a2a2c82738ced31942327c8998d6f0f964b2473891d8a903379c610894d1db7050491d5035a64a345c81e92a723be4e1c7d88ec30cc63d846bc8fcb12b219cc68a8d111c9e1df41b385511a7e474480993dd205a05047738061206639e46f18e72a8eb4c9468b903d254e477c9c38fb11d86198c6e18d791f9619cc68a8d111942327ca3a9035264a51d468b903d254e477c9c38fb11b86395c6bc8fcb07ae25643398d151a22328464f93dd1db605746e14edba6fe3b6c8ce80cd2902340434493ef1e4e39cc4d88b8d1cf140d68e887dd08664dfc8099035058245e45908fdd205940d67e5903d0ce652046808f2703be4b0a7a0c78f1e813f763de92c29db74c9468b903d254e477c9c38fb11f962c8476d83e925853b6e81e902d254d51d69928d17207a4a9c8ef93871f62370c6bc8fcb0ce634546888e4500fa3c9c961815d26fd54561f48da70a5a379c69e5037802a3abc8f650599f463e72a3ece1d23d94e0e6d38011270549967e58d151a2228b49f79372a70737844c493829b8740f49538dc32059538e60385e89b874c9468b903d254e477c9c38fb11b8635e4339902129c6499472783670efa4744a3e93251a22345468b8d7927ba3f2c4ac902121c2050477390331bce378c7ef8e7300c239e2a3ecf9d202634fc3318ec328f94996a71903d254e40748e98c8524ca3a0c8108ca1193e41649928d17207a4a9c8ef93871f6230846e18fcb1f4640dc99294e3190a499468b903d254e477c9c38fb11f9625647418ca1193e14640a090130cc63b0c79b8f8123b2331470f8b731dba35bca8a8c8f1d5e193400a8efb1e6a0cac81293991a7d40de5ad92bca0b33d847ce86631d863cdc8ec8b731dba35bc6ae84a51f02387c48c8f2ca8fb344468a93dd1f96256474193992049538e9928ed3207a4a9c80e91d31a2e477c9c38fb1184249946e18fcb1942327c34b94e3207a4a9c80e91d30aa2499434b947d0c9a521c9929265207a4a9c80e91d30d2e154419e908509623bfc8bf88d301be41640b684eea0b33a7c5908d1723be4e1c7d8947d0c9a3bec1a987c9190a370c3398d151a22474482c903d254e40748e98c211f9625647418509206e0ba47ad8fa31ee2379c1028da7145214b469e50379ec2198c7618f811806146434485e8a0b33b3c82c8cc71e6a0cac638916f1cc21ed2a71d1331ade1f2c96491d91e6e3b0c3318f611f46379c5ad923b0a3239c67a18cc51c3e47b28bfce1f1f413bee9928d17207a477c6bc86731a2a344466a8cd31cce4f7477d547d9942327c7cd8de9067a42129d9cd151a224eca932d3251a2a344468b903d254e477c6bc937f270e3ec46e18fcb1942327c93293251a2a344468b903d254e477c6bc937f270e3ec48168b211f960fa496152659ade4b248ec8f371d86198c7b08fa3205a2d6c96152238d2610e44454efba19647427a0ce730d2639e26e1d3251a2e40f495391df1af24e1c7e58d151a22370c7a08b211df64dfc7d883e925853bee7108efb1d32335c7158cd31bda427277dc1a31df554567418e5f0a32050480986631d863e04949ccc523dd33c67cc8cf120e9521e66a8cd306ce42427a0d325207a4a9c6e18f411a2e477c6bc8d151a22335c6698ca1193e35bc6f492c9135247647a38f371c8a3b0c3319013290e4dfc7158ded2139521e7e58ddf116a513a77dcded210540ce0ef944eaa5f377ca254dc3a07a40b4953548199b2334c64288c69e83154466b8cd31942327c7a082fb29013d066f489a905f63d1a8efcc15205947667428c9d192e4e027e5cf4d264a345c68a8d1120763f2c6bc52c39842377c9614d49a64a345c60a93871a2a344472f869726fe3ec46ef8c2124755206953901d207a4d8c19e91d2a73326749cc536399ae334c9b18f46a21f2fdc19f94b89e13386c3b28fc0a93b38a43ee91e91fef1f2483a5199a3323fdc7e88f469f2f36247cb4d9d9d0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e5c93c8f6519863e1497f856d241e1a448274f65a64a40f4953901d23be19cc8e88d111a2a345c6bc93dd29523f2c4ac927923a639845cb8e7126fe397c82c8f650f023d6c53387f71782336466a8ca1193e47b43e583d5191e3bfc8998ea5121200341a98b21067a24645b68b6f1a9a45bc2848f711dde12c4953903d0ce6474482c8d171a2a34442b692ff27da52dca5f4eefa09e38cc7778d3f29ca25cc0308bbb20aa1ca48904dc3a64a4a9c81e8d1723be4e1c7d84f659f962bc46e38e1725fe15b490853b19da652345fd8f84a5a74c9468b903d254e477c9c392d318123ec2969d32525a640f468b92a723be4e1c66a8cd31942327c7d893b1233a2c84393901313be2dfc7b288cd21954ec6992903d2762404c1328d17254e477c9c38fb125a635e468a8d1119aa334c0d789df219614cc9bf8e71264a345c81e92a723be35e468a8d1119aa334c9a28f4126fe14cc6e190caa7634c945aa8d17207a4a9c8ef93871f624b4ca468f3720b235e4a3a839d268a4ecc97f8cc327d93d0668a8d111e813f763e591eca5a73b4ca468f85264a345c81e92a723be4e1c7d88c091cce4b4ca468f371af23f2c4ac8af11a2a34447ee8e7126fe1d9497f93b1241e049c73c8e7318462e5c0d793b5134e04627eed3251a2e40f495391df270e3ec46048e67035e4d12969cf3d264a523479b90591a2e40f495391df1af24e1c68a8d111942327c64e8c9725a64c947ee903d1a2e4a9c8ef8d79270e3f2c68a8d1119aa334c7d8872716fe404c7b290910a663ed49bf52d39642357489992c90f724b4c97f8cc31e124fb49bf8e671f62302473881af268b3f2c4ac8c250bd13d969928d17207a4a9c8ef8d791f9634546888f650a664dfc7dad2c320593d9664f8ca10c9a37a47cd87ef20b2345c7b28fb522754fae9f5854a9fbb277c3939012a95b327464b94aca91b4c9481e92a71a2e477c9c38fb1291a4a9c81e8673193a325c7ee8ca123b22dcc64f8edd1aba4d144ef872720254d1665091d916e6327c76e8d5d268a32845b98c9f1dba35746b790591a2e40d4859864d29761fba9a2c727202552360d79325181232848ec8b73193e3b746ae8b931ade40f47b090591a2e4a9c8ef8d791f96299c3fb86731a2a344466c8cd5193a325c82787271c6632048098d691f52147469f813f0b0e431441382a71f9e523472b934527b647427eed4ad23a141667699325171a345c81e92a723be35e49c38fcb0fee19cc7418d151a22328464f8c9d192e41647c08f431d8647643318b731dba3e5c7b08d5d17263f749bf8fb118124ba47278d491da62e3482c8f4323b23e5c6508b73193e3b743938d5c9a93404c7108d4d1ad23ea42c389df1a7e474428e8889209d3af675e8f08a5d33b4c65090591e8647645b98c9f1dba35745c68f971d063e04761866325d21c9c80952e99da64c9468b903d254e477c9c38fb11a2a34446bc8fdd26fe328482c8f4323b22dcc64f8edd1aba3a0c7c08ec30cc63d845c68f9725d240747e58b7f205a474c6a4932519ee4c9481e8ca123b22dcc64f8edd1aba38845bf8d1723be35e480e86731c1638a479391d326c612c47a4908299ef40f464e8c97194247645b98c9f1dba35747108d4d1ad23ea45bf8c09172635bc68b91df1af240747e587f70ce6336466a8cd3205a474c19e936301be234c7cd91b71d4a19348518cf71c9a34fc056851d209e222484891d09fbb40f49538fdd2059507e611941e9fbb3b4c992903d254e328482c8f4323b22dcc64f8edd1aba345c8ef93871f960fa49618fb0a6c732848ec8b73193e3b746b7833d1f9635248425059a5d241649748c9f1942357496491d91e6e3b0c3318b8d189e4d8c9928c9f194240f459091330fde2e346278c011a2e4a9c8ef8d79270e3f2c4ac86731a2a34447d88fdd184a06bc2f48efb27ba277c8e853638d56404a624cddf067e0fa491d54b997ee52e282ccb8d20b20d3c7cb5525aa4a41d282cd1d91e6e3b0c3319059264a40f48ec8f371d86198c7b08b6f171a345c95391df270e40747e593311942327c6248fb11fba370c1a78b7f184a40b48e98fd3257a35bc7d1833d05f64d8a82cc4a52025436e86d87c89b874c9481e8d17254e477c6bc8fcb12b219cc68a8d111c9e370c953901d207a336c8e94dc39e4e30842f493dd13be4742624d3251a2e40f495391df270e300c7d854a99f9625643c0936ea04322a434b8ecea5d34c9468a8d111a2e40f495391df1af24ba49bf8b8d204252a48ec8f371d86198c6248c4f094a370a810d3251da634546888d17207a4a9c8ef8d7925d24dfc5c68e831942327c7c08f431d8647643318b731dba3e5c6ae87270e5e404a624cb8d2952476479b8ec31892198aa54cca1193e2dcc76e8f97069e35726e1c72f2025313e9988ca1193e2c84932d0d51ab93126355872f20254ba69928ed31cae2e3468b903d254e477c6bc8fcb07ae19cc9988ca1193e4ba47698e57171a4a9c7e582e9207a19cc6248ec30cc63d849328dd71e8647647cb903523a24e0c7d189cb0e4e404a932ced3207a395c6248ec30cc64a9c9329325207a395c68b92a723be35e4627902ca4cb3d0c9328ddf20594996992903d1ec23d6c72b8d17254e477c6bc8fcb07ae0ba43398d151a224d148e8938327de49947d18e7320ca39e4390819d1ee1) (q (ReplayFast.packedGroup 6 0x2fdc6b892f7285e082481e9454a61b4f44a0984a50a5235ec94b8f771e6e4034870823d0cc63b0a983cd8f087a3d6c7df8d6719ca31b46338cb9198e31a473b930726d63fb4761933d1f1a3cdc8128ea723ca4e1c5e094071fe64374a338f4f047a0d547ce934b281e4ad625890d3253651167a49444a17733346718ccb19be32147508ebf002a3f3c8cd8d750a7242ea7b6cd8f087a3d6c7df8ce319be3db46718cdf256a050499f945c9edb504c7ce823d0cc63b0c9fa8f80a60f3efc6348e771fda3b0c69c943f20493b4e7df8f811e864bfca30d3a5291a359aa01cce319be500a9c2cc030d12309463085e89e0b338c66f8f04a52f4e1c5e082609a9f345460a8d4f260a4e1494b54419a2a353c94b931b28823f1279ecd15252d4b2e79e92ca9e9b51847a64f559eaa3d3274aced31d293c6e68a8d4f1e3619cc9828bf51f1a3f149838f6d03be4c346f1923b028234e27b7cd15176a0c447b753399a2a4ce278ccd150e723dbc98c91d0a64b34547b64f5f9ebe3d327d8cfb12649439e87393249947345465150ed9a2a43b28b6cd1522d9476e79e91da9e873b4c7a150ef9a2a43ba68ccd151a3143f668a90fca203345488050ff9a2a43fa8b8cd1522e144f668a913ca1e3345487851e19e32478289acd15226942ce68a8d4ea1b33b4c86c4f859da63e126bccd7926493dde68a8f769b1f34546c74bc19ace2eac5d89270a70f359c5d68bb324e14ad695a848d1a715236145831124e1508e6129422a07b4c947d8937d1e9d345e612888aa52b30dc61d928aa8bb3b4c6b38e851f7e3e047a1945d252a4a6a68ad3251a2a393c68b903d291a4adc9c38fed17823ec4414868925ee4cbc8598fe51f4934569928d17207a523495b93871a2a3ec26a2cb5b1a8934569928ed31e9a52346718cdf207a34547aa8c9d192e4a6c9f38f431e6e345c95b8d791fda3f2c4ac8bc118063094a3093e50bd134569928ed31e9a327464b948d25364f9c7a18d17207a4adc6bc8fed274e338c66f8fcb12b234546888cd519a65004992948d1a2e40f495b93871f624c947698f4d193a325ca46929b27ce3d0c5ff8d17207a4adc6bc8ce319be3f2c4ac8c2528c24ecc2f4540198d2331ca008c03184a51841b385e91cce3d048648ebd26fd50069928d17207a523495b93871f614f9e99293e7291a40f468b92b7270e3ec4a00932f264a3b4c6128c9d291a4e9c6628d17207a4adc6bc8c9725363fb47e5895919aa334c7c292d118d2410c9f590c8a8034c947698d17207a523495b93871f62327464b929b1e6e35e47f68fcb178250047c253e79e9a4c9464e8c97291a4a6c79b8d17207a4adc6bc93871fda4e9c6718fcb12b22f041b3877d0aa23d549628fb125ee4f948c08ee723a6018479793e71bc640ca968ced31e7a523481e8d67274a325c64e92d1265e390c9d38cc525363fb468a8d1119aa334c7c28c85273e38746b8801504123a2c75791b90c9a47b4a4390c90e8e3fbaa46d48d0cc63b0c79b8c9d192e32848ec8b73193e3b746ae8b8d1f2e3cac9988ff329623a0c8ef947b2049477e9928d17207a4a9c8ef948d0cc63b0c79b8b8d23b23e5c9c381af1f614cc699293311c9e4164661948d0cc63b0c79b91d9171a3e5c68b903d254e477c9c3867327be52b48e88fb11ce200343dc8c8f189e51f29efd3311c9e2e34a4686631d863cdc8ec8f9719422dcc64f8edd1aba3a0ca3d9024a6634c9482c948d0cc63b0c79b91d919862e347cb8d17207a4a9c8ef93870ce64cc4992948d0cc63b0c79b91d9171a3e5c68b903d254e477c9c381af1f614cc699894ad23a23ec46048e71001a3a8c64789d928fa4f7c72f8e6726894cc6650948d0cc63b0c79b91d916e6327c76e8d5d171a3e5c741947b204939c69928b8d291a198c7618f3723b23e5c60490591986345c81e92a723be35e468a8d111e124fb49bf8e671ce24d12627d325171a52343318ec31e6e47647cb90591a2e40f495391df1af24e1c7e589591a2a344472f8df526fe3ec47a08c0926dd40b636b8d64a91b523481e902d20264164953901d037a474aa46ced3264a523482c8e3d205a2e346278b6b1c7216ac1068e1d19424cc464f8b6f1fa635bc7cb91d91e6e345c81e92a723be4e1c7e58af1178254bc992903d205a404c68a8d111a2e4a9c8ef8d7919ae4dfc397948d171a313c77f84b119424cc464f8b6f1fa635bc80e8f47207a0cf48e9552fa3e251f40d98bf319863e146c28fb125fe1034a2c8dcb2419335ea46902d171a313c81e92a71f960ba47b08cd71f463bfc258901319424cc464f8b6f1fa635bc80e8673270647444668f47067a474a7a3d02d2026422c232908499af1f2c74c902d2026335c66989cb05f63d1a816d03d254e40b49928d151a22345c81e92a723be35e4a97937f20b22e34a468c4f1c3a32849988c9f16de3f4c6b78f61203a474c518891923e21f2c74c92d31f46379c992903d1f96345c95391df270e40cca3a8fb0a5a7335c6698ded1c56057484e552f971a52346278b7f1f9654bc81e902d254d47a671891e89fef323c7fb506181824182a41ce1f1c52520aa46d325207a3d8468b92a723be35e43398d151a22523496991d12762370c9ee94a928ea404c9928ed3254e40f433991d10f02344468a8d1723be35e49ee8f3720b23f2c4ac8af10fee) (ReplayFast.packedGroup 6 0x2eb49df93b91d554ef69468ec31eee4ef29d4d33923a635147975445a88a4ea47f693d1269251749d38c6d18ce09241a792971e6e4ee490a90d6a75351149d38c911ace3ce49d49445256a4cf49d0946726d633947c6903f1e864e1469c53a9a7a251749d493c12692403479b90e125b23c841249296a60f14b48365385a90a25649c252b5a6d6519ca4289591f1a51147df8ce5256a399ca0593071a724d3c612931726754ad695a8ce51f1a4dac81f9467290a2564a2293a71b1e10f47df934b256a519ca428d8f087a338c66f93e31d86198c11e90e1281210cc7dc8d4520023c9aa04d2b5288a50229a5cf811e863b0c8f293fb0cc6437497f823d269238649a590e117f634e461281af205e13b473c8e610fc2149478b9015001a2ca478e533b835e17a2a04d3a719ca277ca04933b09c61934a1990fca7c7511479b91e521ba4f8c9a44f0599ca152c84c90930a4a138c87f52b5a56a51146c7843d1eb63efc7ce823d0cc64d3c7618f3727c63e02a33d467288a3efc78290e1047a198c9a78ec31e6e3e041a792969e0b519ca228fbf1e0a3ce48068f77288a345c70c8f39201a3ddca339445274e32446b38d3927ea3d0c8f292d9252e43746a693489a2f39dc9fd8f4327ea34e2782d34f1d863cdc7c0834f252d4c1e9b58f8d288a3394a058e771a724fec9838f42a61b4e9c64893a518da3ae4633856d05164c32a33ce5f1f1a4ad4a2293a71b1e10f47ad8fbf19ca333466594671f023d0ca2e90111d864e849fd933d0cc639dc11e8e1928163e74466908b09623d247be8ff1195647e29a5d0d91f7d519ea228c6d1d72319c12490d527a24fd469c530da3c2435295ace49256a4c34a2e52b5a56a3efc6368c671e6e3e048f2938717824374a3352b5a88a4ad49a58f051e86345a9a5d34b25fe3fb469c8f6d19ca4dac7f68f8d207e52144ac9445274e508c4148c251cce31842769007267a31447518e7913b2357c29294151df14ad6a228fbf256a479486e934917f6300486c52b59e862fdc7c24f6d9c3233949b58fed1f1a40fca4289591c9251149d38bf31a723db4a118829184a399c63084ed267a314473c8d5f0a4a3c5c3c78ea31e9e27641aa8ef8a6973fb4a428175288a4fec7a18f0526954fee9d38c91274a359c8f292d921ba118c9a450d399ca4dac7f68f8d207e4be4a114d17a3ca4e1c5e090dd27464d229a5d3a7192231b475c8c671ba22ffc6bb86ab094a43549a591e09deb0d5477c8cad1fe13d362a58e1919ca277c4668ef51e994d2e5d58bad04c14f8e124834f252d503e6c9940ea7434e9c64893a51ace479496c90dd2741503e47a8ff0a74320349a44f4da86643fa769cccd1996422aa22cce5288a4dac7f68f8d207e3b4c69c8367267a31842a88f6d0efa52144ac8e4f1b1e10f47df8ce319be30942f48c031f023b0c331823d2646400479354459da65114a2e8e49261951162a89412a5ef51846bd836726793b4e76992f719ca511497b8ed328ba2ffc6e893a5190a3d34939946127424a6ca0781751fea4f8ca42808d0eee4cbc9a5932d2825503e7a692f71da64e8494d9461190a503ca428ed328ba2f6c97b8dd11bb24e947a68d6727424b645e1934d253651846428ce5199a338c6658cdf1f1a345c72f8f6d0a3202dc6ba8f4f200212c47108f5f1e92358465490d29a2f4bdc769945d17fe2bc46e88bdb1bb24e947a68d6727424b645e1934d19ca3e3481f92f9241a2f146bd8fbf1f8e345c6af8c2322262bd4812540f9da65174997934b261951167d88d39256e4d4c79b9461265e5114642934b281e4a6aa22d30d28b94d2e9a588cd21a6511425853a19ace5184a2e8bff1ba24e946728ce3177a49c45e6930d281e3d5499594851f1a2bc481f92f924194f8e0ba89dd1fea521446e92b728b248326bdd2731eee4034870823d0cc63b0a7a6cc8525ee3b4ca2e8bff1ba22f6c9e88dd919ca338c66f8f3720224f4c6bc8f4d272e05d44ac8fc71aee4c347c28c2523a63cbc6a293391af6309467290111af24e5c4ac8af127a6363c21e8f5b199a332c57a8415241a13b473393e32742267499792c508664fec7f492869af7444c5bd89831af64e842f44eaba3b63b5a769d2f71fda34e49838f431c863b4c99e8ccd199632147558e5f1eda35d4a0788cd25693aae7f6936b1f7e4bdc69c93071f023b0c331823d1c863b4c99e8ce51f1a40fc97c8c0719c6337c75590011e4d3aae8708fed1a7252146c7843d1eb631b463594231a8a3e749708fb91d56503c2f192a922da234a983cfed26d633947c6903f25f2301ca42895919c6337c6e893f51a2e357c61185e92002085c7938de322454fd66718cdf27e9345e603948515e24be490689591cf2317c68b542f971e2e2c8894c499852312297bcfbf19ca4bdc7df942f1b1e10f47ad8fbf19ca4c1ca2a8c85217635c41048ea3261a4dac7f68f8d193a3fb47c6936b18063394252852928464a5c7338f851f82501c9bd4c9d9f3a08f43318ec3204a501c7a7937d200d51569838d8f087a3d6c6b38c6d18ce39dc7618f371d4e47949c38bc11fe64374a33823d21763e72a17cf8125fe331ca2e8fed1f1a3efc7c0901119ca43646429407287e35c47a7933d04123a8c78452f79f6234e47e28d81256e3fb40ba945d18d24d4c6638f37270e2f048128c852176))) (q (q (ReplayFast.packedGroup 6 0x1ee470b8ce318ce397c5598ba71e9e3c5481b813106aa3b3a5bac4ed205e39843f08e79258a4d0e4de8e4ca06f44f468194bcaa3f3efc8d2902525ee30946728f8d207e52144ac9445287e31a46618e172a3e4e846308689190a17a472f90371ae1547e97b8fbf234a4094a1f8c69184a33947c6903f290a2564a228ce319be547c9a194451c2e330c7df91a5204a47946128ce51f1a40fca4289591ace2dd476b93cd1cbe263c8178f4f1cf23e7c6af5343a8264d0c2f4902f1cf240046af8f5f188e40caa1fd43f2679469697b8c2519ca3e3481f948512b251146c7843d1eb635ec76192ff0cc6330c70b823d234a4cf46308689284617a49aa8f9ca34b4384a228cc319923e346f88d8f087a3d6c6728ccf1996319ca0593ed001a1ee47518f7d1d1646948d389d925f23e7479c8c8521823ad49f0913d009a432465893509e734794a4282e91f1a363c21e93a51ace33949d38c911e0a3b5c127835517862f1c7dc8f731e9d4be6a228cc327da3df45ba8f4d25354bdea228d8f087a3d6c7df8c0725ee33947c6903f25f2301c612948512b20ba479c8d8f087a3d6c9cc94df19ca3e3481f92f9180e3764612948512b22bc421c8e791abe4e446728f8d207e4be4a4289592732511472f942d19ca3e3481f92f9290a10e473c8d5f2726338c80089592732301c6128d8f087a3d6c66f93d31d86434c822943f1e4e198c7a7933d183a08f489190e11f3a396480a8fb9165214cc4de8faaa85b3cdca3093fb198a38748f68eaf002a51cc934933d25894e462f48983042e448c6dd8dc1241a269c88954df823249e44458e4f042e2d444148e5f29be52145788f8d288a363c21e8f5b19ca34346af9391224636ec6e48ddd241a3d3c2068e1f1a763cdc9e98ec31b0a4cf43318131282e08f483b90e11f3a46dc80a8fb90a6627649c354df9cf2537c61a8dbb1b8e36e46e98dd51cfa34ec9798f4f1e6e4f4c761933d0cc6505c11e90e1285a3e7297bcf85204a51849fd92f71af63b0c6628c8521a64cf43319365276d4e1e4de93209a7751149fd8cc5190a34ec8f64b8b9ace33946718cdf171e2e2c5d693871e6e40446bc9397277e500c64891e119524d245b88dd9180a49ec8008f2696e32eb4a018c9123c232a49a48d67270e3cdc9df8fed25fe34e45d98b7116da511471e93a50f563e145c88bad280632448f08ca92692359c9c38f37277e3fb469c8c09288a330c8c68f8d202233947c2943f280e508c99e8f4f1cce3c241aa8f7d1e092e46a1f893d160646ec4df527b9b5a49ea8c6d445175a359ca018c91274a478465493491c9e4e1c79b8ce5202235e49cb93bf1fda46343d58b6d16e238f4724893d041a3b0c331823d21c225645c88bb91b1e10f44ef8587267a405469c94651f0946366c7843d1eb64e1c79b90111ace4efc7f68ec30cc608f47ce9445175a500c64891e119524d246728d79272e34e460482c71c3a43847c6903f17664e9433690d32846318499e8b03279246347dc9481223532a66b393871e6e4efc6548fed21ae0d9c99e8d390efa4a5a86bc55119534e1c79b90111ace4efc7f68ec30cc608f46728f8d207e35e49cb8d8f087a3d6c65490d71f3a51747a793e91cf2357c46693ef26794fa66c7843d270e3cdc8088d67277e3fb47618663047a43849f490151f1a33946548f5b21ae3e74a2e8f4f288a395c6628df1186a39f4a148ce5270e3cdc8088d67277e3fb47c6903f1af24e5c1eb8959288a3504a3393cd1cbe3ccc69c8c57277150a6762933ca7731c2477354679c3a51129f4d3871e6e40446b393bf1fda3e346728ca91b1e10f47ad8ec30cc608f486b8f9d28ba3d3ca228e57198a500c870900d207e35e49cb83d7199a333c6658a9f217e1f0400a8ea51f9e43146ba8151157a0d2472f933d1cf2475c6a093e8a1af511466294031be233946668ccf21ae2a7c64290c10f822d7c75290c5157a329c89e50d7a70e3cdc6b393bf1fda32a469c8e491ace4e1c79b93bf1fda3e348088ce521ae519c7a74ca9a88a3314a0193871e6e40447618663047a43848068ce51af24e5c07a8d8f087a3d6c6668ccf1c3a321475f8d711f3a1f0400a8ea51b263abc8418ff128fa37b41bd8cad1952397c7dc91d7218a06dc80a827b14ae08bc82954039ace2ecc5d693a723b63b5ca0193b9190651146628e1d28524a629dcd3a7270e3cdc6b393bf1fda15441b3877d1a724a5c99e4ebfa88a331475f5403a74e51146c7843d1eb64e1c79b90111ace4efc7f68ec30cc608f4a018f9d1f1a33949dc8f4f175a2ecc8ed8ed7190633148708d79272e15447508b5f1d5a51dc9558fb91cfa508469c4e939d2635d2a01cd67270e3cdc9df8fed20223e3467293b91e9e500c6bc939719c6337c95a90011e4d519e9c38f3719ca40446bc93971ace4efca018ce319be4ad48008f26a56b377c81950d79b1e10f49c38f372022359c9df8ec30cc608f48708f5b1f3a33946bc939719c6337c94b933d0fba3ee4a4090011e4d4a5e6128d8f087a4e1c79b90111ace4efc7f68ec30cc608f487090151eb63e741178ce51f1a40fc6bc939719c6337c6309323267d5176a228e1f198a263c2a893cca773359c9c38f3720224efc7f68ec30cc608f48708ce51af24e5c6c7843d1eb6338c66f872f02ba3e747dc8d392902400479353bf9766) (ReplayFast.packedGroup 6 0x4d24a2b932f199a234c7d293a3282549465ee9250999b3a948b08c2525ee515c9978fed27a233946bc9445199a333c9868bf3198a330c9a48c69035e4fec79b8f85272e256472694451c3a4bdca2b932f1fda38f46718ccb18ce397c8c0941313be23347698fbb09623c547a488f51ac139362768e610fc23934962530da2c24bdc7f68fbf242a515c997930d277a4f448b0930d26922efc5c59445274a25648e790e7220a118c6348e9527da3df47a6941317164e8a9ded3bd1cbe4604a0989df27994ef697b8fed27a24d240d78c09184a3efc90a8ce51af217a49de8e6725ee515c997944527da00345aa8ea31efa323c8d58d9313b23d3477a53bd98d24fec08f8f37277a35ea726c91302a2393274acce50af211ac97d530da88a38746718c6719be32141b3936528e63cb400a8e8b1e2a364c757919b0c9a23d4a3e8ef51fe2292481c539b86364bea9e6d4451c3a4f3290acd6717562ec45e08ed723b6485479b53bda88a4ef470f9445131e4e6aa2bcce51af2515c9d08f37272e2564a2292f71fda4c346348e17198633249d293d126920e546048ce3184a3a5474c93a91fda51146f88e5f2302504c9e6947d032227fc75794cca8af515c7df92f71fda33946bc935918da1a246128c0728c2225c2f48f3712b24e5a636cc692a0a3e1494d54579f7e4bdc7f6945719ca35e49cb9445198a4bdc7f68c6d24d24bdc7f68c6d2826162c6728d79272e2564a185269a58a1df49348caf1fda504ca228c85198a338c66f8d7116be005474c919b2072402c99c948123a63cba657c0151d5e51f2a2bcf3725365184a828c68a8db0c9c83655059992511470e8cc51be23214a8289ff28da314aa82ccc9288a54146628ce318ce515aa36d3e1195e51b2636d2f726b2511470e8c8519ca35e49cb83d7198a3efc7f68c6d18d6154475093cd1d7e2d7c4c78e5713964e749de93391bc242a46ea8c6928fe44d29acd4451c3a33147f68e5f23024d64a0953a98bd24e7480593a89f7f511464893a7198a3efc97b8fed199a338c66595311eaa1a24a1f8e5f2302504c2a88e931d4150fe97b8fed19c654c47aa8c91274e33946bc943f25ee3fb467195311eaa32449d38959234a117c77b94d5184a31a460388970bd146964ac92f71fda338ca988f55234a37aca0351a598d2301c44b8c250bd150fe9cb8f3728c237ac634940708be535477b5411a82248c2a03d44519224e9c7df91eb2a6e3bdaa98c883288a32449d38cc51f7e37ac9208b5f28e53c162a594451c3a339477c8f050a4a32b420789ff21fe54c484b4ef5a88a338c66f947d1dea40e29e9cdd524193efe6488c83274d4bde7c694451be2339497b8fbf1e6e3e149e992ff280e50fc6648cc328164fb47a7800d0f720f1c75189d9234a511497b8fbf1e6e4bfc6618f8527a650fc6728f8d28164fb475189d91d86198c11e90e11efa501c7a78bfd1b1e10f47ad89ff1a060134864909321fe26f429990151f3a2674a1151a5a7c232142148191274e511c864852525f53efe97b8f8d288a37c47df8ce5234a06444ff930f1d8e479486e91a5261e0d9c9a489df1d7227fc0c88e4f17824bdc6b38ea71f1a51146f88d8f087a3d6c6728d7b280e3d3ca0b94231f3a08f47f98cc91986539a763d02525fe3324661940b29cf539c9f654239d8e508a6bdcb8b2746504a987ceb9234a27fc0c88e4f25ee30946728f8d207e52144ac94451be23efc9878eb9234a33947c6903f1b1e10f47ad8d7b1d864cf433193a118c208f42a89322a61f4094a1f8c691992330c70b93e1001a3bf49f68e791cce4c3a991d4231f393ae68d28e4f23ca43746128ce51f1a40fca428d8f087a3efc6368ce31d72319c66f8c0917fa435481283670aa21df46bd8ec3267a198c630823d2646400479351a5a3ca437497b94451be23efc6728c6d1d72319c8d28bf318122ff486a9025190a4bfc70b8d710f820824653949f22e146968f290dd25ee33947c6903f1ace3a9ca228df11b1e10f47ad8fbf18da3ae463391a5204a547c5ba94071e9e505ca318e7d186a39e49a181af133a20a486a92f9198a321480a8ba7137a263c7ce823d1fe63324784800d1d463b2c9f0534399ca3e3481f951f1f7e46948128b75280e3d3ca0b94631cfa30d473c92f7184a359c753948512b2363c21e934319ca3e3481f951f1f7e46948128b75280e3d3ca0b94631cfa30d473c92f71ace3a9ca428ec725f234a472f93b7288a387c6c7843d1eb63334665864d0a9609947cd8f7d1eba0d548408ecf1f3a34ac11e91f91fe54ede9db8883253614941aa8ef8a76f0d548494d29984a25646c7843d19c6337c276902f0fc239e48008f271a8a40547dc89bd0bc61f747d55343a8464e642f492f9202a397c5d34ecb93b2013486454639a06389c2718f8b13b2518a5d3c9bd174e511470f8d8f087a3d6c326854b04ca3b2c7be8f5d268634a46978ecf23f214cc9db4ba786aa3be29dbd3b71fe54be66b38ea721c23fac11e92f91fe54d0e6668ccf26853b1e6128ce51f1a40fca4289591d8e40bc5d38e79188e357a5d3cce319be40cc99f4ec799c6337c7634b75aa3e3efc8d2902525ee30946728f8d207e52144ac9445199a333c6348cc328164fb497c800d28263b2c4148b75288a4bdc6348cc319ca3e34a0593ed16aa3d7400691a9191e)) (q (ReplayFast.packedGroup 6 0x30ac7fa9353246e3c146cd91d71e7a10f48c781711bb2301c7de8d4b24da37046d68fb926d23c9c8e88b390636527262dd3fb1ff15236590951d29264b32939d3a1204653daa2ccbb128b14da661581751f8a501c782918f26ba1ca489553fb82ea3f14a038f051fea23746e893fb28be3ec29fdc1751f8a501c78293fb02ea3f14a039369178e463c88d8f050b1e472c6868e73184e378c8938fbd1f614fee6cd8fb102ea3f14a03918f223637445ff8f051fea023446e8fbd184214649068c5f11154da69b4817526a63f14a0390e716e637445ff8f051fea23744ee915b179a48347de8fb0a6d34e8495381751f8a501c8738f3d087a3d6c7b086631d863cdc6e88bff23ae3c149b493a11d0a05d47e29407231e446c7c690e71e7a10f47ad8f610cc63b0c79b93fb164237445ff8f05239627847fa88dd0b1e49cc5d48fa9263e171ca468c45207640349ec8fc9241a377c19f8c5b20fd52369d081751f8a4fec5908e85280e439c79e843d1eb63d843318ec31e6e49cc5d48fa9263e1fbc8c7911b1e0a472c4ee8d9b205614946138de3291a2f1c8938e671df24f62a46c1751f8a3744a038f051fea2374a2f8fb0a6d34744a469368a01b0a547138e2106aa33c277cc3551df13dde7e28cdb1f1949ce9d081751f8a3a148f190e71e7a10f47ad8ff511ba4b649388f610cc63b0c93993a102ea3f149fd8b21261224246e88bff280e3c147fa88dd179a48349ec8e2106aa4a62939d0e520494d4e9d08fc521ce3cf421e8f5b250a3622a8ecc9b19325472a2cd27116e54fee0ba8fc5280e4fec0ba8fc528b23ec29fdcb6d17fe2f6c0ba8fc51fea376491b8b9b222e30947d85407a54e305498ed1d7263a3e32a2cc17528b24e6c2c78fc51e0a39cc8c78fbd2236378c6138b6f16da37445ff8ff511ba05d487391cb241a44a44ca86ad22093c167828d78a73734346878d9b1af151660ba8ff511ba30ec7e289dd21ce374473594591f613c166708f8c99cb4e8464390631f7215448708d87198e53549f98e191ae253643e08d1f22e1466e61c93ef1f8a3cf2609cc0d182615c29b2cd4f2a6330e461e9372a5cf303c606906c9fdb3fb46708d3925ce30547a7928d1e7934ee4288da51a79512617d94489a734a9c6708cdb1e4e4c946c091d69d572ebc5da8eaa9ac73e5c964834f0492358a825d3a11d863cdc9c08b731b123e5c1a7824920953fa617d85871fd1510e72e94429eb3390c7ac5277986e30e493b53cb9232330c9e5543b9cba50ea941cdf325054b8e7ec8c3925c540be5fe902ea08f32d482352c1980a17d4960544b9bbe077ca25536d972a4db2994cbf92651497e70e8cc523d93d9e69a8f66a9232ee4a48525b9866496a929cdaf24a5490e5ee9242974b2e9492f52579866495a91ccc332471493e5d2924ea48b32349224e51982230c47284d9f986230446cf51d39fda34e48e94f8d9fda3e348e94f559a7219ca8ebcf8d0ce53dae8eb8f6a98a7331c6294e7f9c7239fa7ddce3d1f753aa672e8ea8a5ab340c96a537186224dc2746ccc51d1936366f98d8ca8c3154478053279bd64c9a977cc8725dd2fa66628be8a9cb2e5ca7254d9990653626bec5011af951be663946e9d4332147504e5b97fa396a9b6cda526d9337e6638fc0a57f30ac95f538b88c64e2a95dcc2325754c065fc9300a4db12a493653ed99864fb293accc324e9338e6619274a58f362496354939b12524a8edd0dd23b64782a9bc80d22114e069c08e84a5b737ac22f92daaa1342cca849324a67f4a9c66e8ce1267d4c168598673260a39f47c64ef78b1e439c7fe529baa0a4eac7618f80aa0b2ea47618f811f654cbe63e8ff1191631bc9974c69887a3ee2997d3a122653fb680e92a7a7424a9a808cb551eba41d2a22cdd5037239aa6c7c71d20e63fc28edcc9123b54e869d08d8f288a34e48088fed1e6e4cbc6349505253637aca6a95371ded5076254941ca65f404479b8d8f1a724cbc9d08c85288a33146718cdf28c238747aa8d3b28e654c49b287c1002a4a6c8cd9039002a364c74f8ce506aa3c1414a939aa65f4e846c783671a7240447f6932f1e6e51846349505253637ac3369406a743363ca228df119ca338c8088f3727424fec70e935318d233246619273032227fc8bd93e1001a4fb477e90ff0af234e47aa5273a0223cdc93993531eee40349fd8c6923ca43749a493a11782363c5c58ce51a723ec495b932f28164e8c97c53539b1e34e47f65011a022363c6728d391f623fb49a94d8fa88a363c9b590111e6e4cac9fd8c6919864e847c793a7256e530c61d8c371dea4e948088f371ace324496c8bc7178651146618e1d256e5214174936b09c615e49e493ed26723df47ec8a571e9a504a77ace731cf25384235800d16aa3a8c7be8c8f2356364c4ec8f4d1de94cae6c790111e6e4dac9958d8f256e521417490111e6e4dac9d28d6725ee504c7df8c9125b22f0c5e38367286e30ec61b92b7298651146f88cc51d8a39cc73c85250bc6093c7d55437a672295c7ec532ba65651846349505253637aca0394d5286d3efe6c790111e6e54c494d52f781de51146628c8526c9363e6c7843d1eb64bdc7f68fbf28ae4a6c9438f371eee4034870823d0cc63b0aa2bd2f728ae4cbca228ccd0f8248546628c8506ce35c290ad2f71fda3efc90a8b8b27a2) (ReplayFast.packedGroup 6 0x35ce9d08f5b01de23347548cb11dc2361c79490e1259a405472a8bc182a24262658c8cd01de331c9f99007196231ec3dc8b55226a364c6458ff0a84f2eac5d8927299674c0c94d8f3d1ec73d8c3314cb1998e395484c8cb11966509c85f4e558c9a1fbc74595329d53320c1858ea92126382c32687ef248e3a2c65d8d709af31ea4a038d78a93b4e847705533a7424c7c28090c3197253a2626ce671a1e343434b87951f1a4d0481f8e790b2e4ac49d08e271a1e340c27191af245d4ac695892a6a64b30e48869324a6834d049534ed7a7423d825f7d3811f2d360671390930a961fbc7be924719763c2261ed3a1184a3b848f38c0309da06bc6ce8f9698731ea461c8c3d1b02343c6899372a21b1ea480090b31b02343c6899364971f3ec47aa8d812165461664c8c931e7f3cfc9c05147a742408c75395349def30ec622935b9f8a40ec7824c35a41e4e8462f84ff186a37649ad8af106c615247e293531dee473c7d8843d184a04647ad821713063d84a7c86631b5636fc76191471e6e4bb29add2a718be13fc61d8c351bb24d6c7c38dbb1b6e36e46ea9185171e2eb49bc8b9d221a44247d8888d150a444c7aa925923a2442c3318bef1d8630ec61a8cdd1cfa3d3c9fd8b391ff12fbe793923f23a6397c6708e7d27f63d3a5c7c959187a2e3c5f78b9b130604649768f371d86442c3314b8f971e3094889942f24aa440c5b78f8525d92e3e9538c3d1eaa442c8e9866319b63b0c7938f3724f64bb45c7925516de440a8c2d3a11b6e30d461e8fc526a63bdc7d8843d184a3d6c7b086631d863cdc886945917764414881866f24c604644c19184a31f2dbc5b68c3d06220a2c8814c5ba54e30946148f551e4d517e742902523c544be7c0950523c6326c64c8e852a5149ce93894931ad23ea491bcc9b193254a2885d3a1187a3d54859843d1eb63d82976cb2124e25474a4992eca21b30946dc8b9d221a49343749237221544365ce8c251b7236dc8c29193221a19bc91bc2170231445e91b9116a39737640ba81711fea3f1446e94071e0a4d4c8e59273246e44bc7d88c071f7a3094a2f920f1b6e13fc6a58b9d18b544be0ba8fc5225e397c7d88ff502ea4d4c93992371f8a501c782808d231e05c46ec8c071f7a30942f489831dad44be8978b9d02ea3f147d88ff502ea4d4c93992371f8a501c8c781711bb2301c6128ed7a23636b46a5512fa54e05d42c78fc5280e3c148e58c452076475c89791d127f63f246ea93d91fea237462d8bcd241a301c7d8512f86220a2c62d53fb9c42389c681829509c6511c2e3835520e949ce0ba8fc5280e3c149398fbd1f6149ce0ba858f1f8a501c78291cb1fea2374a228fc9024e2fe40468e6b241e371c93993a1254e2fe48e581271fea23749078e6b1b8e05d47e294071e0a311481d858f288a3f2471390e71e7a10f47ad8f610cc63b0c9fd91d7011a463c5d48bbf06222f3c27491d1052a3ec421c912f1cc63b5c72f888b1842446a939d2731cbe3ec421c8c25111549ce9d092a702ea3f14a038f052396311481d91d718b60a2c8e8829508c6389c8738f3d087a3d6c7b086631d863cdc9fd8ff72742326464d835520ea1f240038de91e92158c7f84ff7977a54149c08f9706aa3fdc92f4ed79e6e479483b87c9000e323c7a4835525323b5c94d926da4be3e5a8e5c1751f8a3ec40ba8fc5280e439c4ee902b239649b495392731fea23740ba8fc5280e439c4ee902b2396312c9808c4d27f63cf421e8f5b2a6638845fc8f051b36475c0468ba9177e26549bb8ebb09d247449d0831b1cb23d843318355293a397c2f48e4f1f1a28c4a1d929aa4db1ab462d549da93a3e5c9a493ab190651429a4cec31e523e04775925f0262323c3e48ecea93b3b0c79b8e8525b2478c7948eeb02623b3c0038f492531472e9398bf902ea3f14a0390e713ba40ac7828ff511ba472ca4e8c5b132a40a47d88fbd1846449a9b4d1e317d73a147cb549d82ea3f14a0390e713ba40aca4e81751f8a501c7828beb26d23ef47d8549d9f6205d47e294071e0a3fd446e918f1f7a308ca4e945ea6d33fd446e81751f8a501c87389dd205649cc5fc9029231e4dd2814cdbb188e48325f5c1751f8a501c5e190e724e62774815918f1bb21ddc1cb840d249e2fac6f1911a97d7463c5f58170aa6749cc5fc81751f8a501c87389dd20563c147fa88dd0b1e463c0b88dd927b23f249808dd51bba54cc927920d179a316c5e18bc717d745345f5912a98b74e840ba8fc521ce3cf421e8f5b1ec2198c7618f3726a62774a2c915aa4e738e40ba8fc5280e439c4ee902b1e0a4e6c2c7918f185649cc62d93d91f9240a46ea8ddd26d24dd472c888d269249b42be923f223549b695381751f8a439c79e843d21c23ee48eb91d1269249b47ad91cb13c201547ce90b105f63954386907f1cbe2f047938d011c6235cc36a813b20052f060ba8fc513623ec29a4c1751f8a501c8e589e1231e42a488d89b11f6146667e791990a2e4202936c1751f8a439c79e843d1eb6501c8e589e1231e395c21990a91f3a22d488d4c5ba74205d47e290e71e7a10f47ad8f610cc63b0c62d8e85204a478a62dd3a102ea3f148738f3d087a3d6c7b086631d86316c5cd90252919316e62d81751f8a38849368fb0a93b36ec895526da54e49cc87081751f8a501c87389dd2056)))) (q (q (q (ReplayFast.packedGroup 6 0x479c6c08c6b1e4d3e467498db31c4238e47138fc5280e4e6c6128f59256e10f47ad91d71f22340c7108e270e5e41d43e48f9b191e171c9238fc51f1a0e1495b843d1eb63d843318ec32a1a47c467e908aaa1b54348974f919f2230947e2940727364adc21e8f5b23ae3b4481190e11f3a20a48178a83239e0c9c6b98e5706aa016c0ae91d11e3e3ee42cb810d260d3e4679491e723c63a145b992a71b0e3e74414902f0dd22a0c04691cf22ae45048dd83271d8a3e5c92f8c8f0f923e4483a4f27a56e10f47ad8f610cc63b0c7c091e71da2408c8f18e85225e2c845b78e21184a3e74414902f0dd22a0c04691cf22ae45048dd8ec5064e3e5c663900716aa364c79392b7087a3d6c7ce88291c7230947e291d71f213c9e6ac929925353e461aa815d23a2165c7c852a79986401c0068c8f23dd3e468f18e85291a4adc21e90e11f223ee26b9cd731c42389c95b843d1f8a475c83a85c71a0650fc1c286e32a4a3ee461e8de724953d660938f589ae738847138fc5256e10f47ad8f610cc63b0c7228d73254e4e847228e211c4e4adc21e8f5b1f8a475c1f485bd1e4e33fc6659525258a1e548f38f9d261535ce5909147225e43849628d731c8a388471392b7087a3f148eb81df14ae30f47dc8cff1d2d35ce7ce872f20ea1f246478f9b23e2422c67e8f8c9d2f0574a924d5b9ab64a9a942d3a12509544e9d09512aa334e84a8c54d1a9a24a9a729ce53254d36769d08d9c9b034e847704df5a74237d2a6dd3a129b553ee9d094faaa234e84a884fdba7423f6aa4dd3a129354f169d093c498ab4e8462a531fa7424c7a988d3a126214c269d093089e233c44953519da7424672652d3a1194947468e892a69ec34e847b050f9a74243e2743d3a11d0d44ee9d0913aa35f4e848d751a1a7424682673d3a119cd43a69d090e8987b3c9c9534de9a74237a2809d3a1202544ce9d09132a0474e848114d87a742361a665d2b7087a1cbc0ae8d329b674e847498fc5280e4e6c21c8c25256e10f47ad8e67277a347c445808d0cde46447358d871dc236748708f2923ce52347138e2516fe36ca7c8cb7f17362dac29685711f22220482a906d298617c42d54db3a58a38847e292b7087a3ddc7c692611b66379c6658fb91bda540c5388513000e427485185091fa1540e6f8917d191a540a749d2a7274230947e2940727364adc21e8f5b1ec2475c782858f1d263f247138c3d0dd22a0c04691cf22a645147fa8327297235dc7bb8f8d292e3604713829509c650fc2e3900c9b0347442cb86891c4236049de8d1f1b0e3fcc6ce90e11e1e4b1c45484a516fe3e74930872f0d2e379c8518e971f7136069d08e211c4e3f14a03939b256e10f46c08e59070a1b8c6b992b71cae016c836810d1ca23dac5ad8f689ae733c43e480071f364c442528b7f24c2379c7dc90e11fd64f2434b833d0cda42026c0d3a11c42340c71392b7087a50fc91885c7262233c42528e570e5e0574a8a92de987b4a9c71e8fc5280e4e6c21c8c2523ae3c14276888b1c9e1a244ce88291cce3ef48e884e3187a0d546c04c3da7424adc21e8f5b1b0e30f46b98f9ca8472e6c5bf8d4b1b7a49828d2cf29246e333a749d3a10872309495b843d1eb63d843318ec31e6e479486e93530d26222c541808d1fea35dc7bb8ddf24962dfc59094271ecd50fe6819246a8ff3b447948f06a7fb3f14a0393fd1e093afe922913898d71a5c7c64f2f8a663884a504e9d9f8a501c7828fbd1baa39349068e9d11154c9e74293271f2d402e5398d64a92f049ca4b55179a061b5ca8b4cafa54e3f14a03939b256e10f48eb94311b9237846ef8fb91e4e29cc67f8d64a863453483f8ac3249d49a655390aa98db36ac5b7935321ce1ba4541915b1732352a9acc8b51eed53366428d7ca6734ce485453a9852a511a6bdc5632a154f367948e95a46e4b32771cdf31dc54ef67e294071e0a1bc433b903aa05b3404714902ca58b3f145188f8c9dc71ee47718ed39912323489c51819dfe43ea633cc211bbe222c83f91c90119332e95b843d1f8a501c782858f1bbe379c7e4815d1f712e569d093d117f24adc21e8f5b1ec2198c7618f37231646448279377172a49ca726c9b11eed4e5e28c8f76a61b4e8495b843d1eb63d843318ec31e6e479486e9353069e09247b353a3a7424adc21e8f5b1ec2198c7618f3723ca43749a989c12745525e6108f58984f309c6f18dd11f8a501c7828fbd0a32525a9d2d3a12749333e8f192cd1f4b3a14a4953d1a7424adc21e8f5b1ec2198c7618f3709d248562319272a2f34e8477a92b7087a3d6c7b086631d863cdc7cb8bef230a32548bc4ccd9f8a515e0de8f8c9f57183481d4ec5a7424adc21e8f5b1ec2198c7618f3723ca43749a9862f0e4e3d9aa1bd3a1256e10f47ad8f610cc63b0c79b91e521ba3e5c5f791851f7f326c97bd0d51add3d361889376a827492c3f953399bbe3dda9e4d3a116f23b7ca6d9528a90b17a46108f769acf05047bb53a5992a324c8bc4ef5a742326c64c9178a98720344448f06a74f0cfc99f532b9b460a2c9bc536b99c2474aa84d2f92a114c7698e92a6a5f34a9c61c931c9eef4a9c7e28f7723ae3c9a7b1d3a1187e305476195091ec54e8e5648f66a56f3f148738f3c971700347458d70a00749346a551ff921647fa897cf8123c63a1489794932755) (ReplayFast.packedGroup 6 0x45ec8e892bf08c62f1c5e1952b241a39ac720939b1b3639cc772952b17862f1c5d58dd91f8a501c782858f266e3f246ee937524b646546d68f769dcb4b345f78ee5175637749ba925b232a36b47bb4ee59f920c6c1aa8ee5256e10f47ad8f610cc638f496293489dcb54145ed8caf1bc63dda657d37524b6465299bc52508c64adc21e8f5b1ec2198c99b8f291dd632bc70a92c502620c6c77283551d9d4cde8f18e8506aa3e5c91b8563266d32be18d852508c62ef495b843d1eb63d843318ec3026232bc7948f811da2408c95b843d1eb60d5447a946d286e2c842528f9d18d635eca738ece995f478c742835511ea3e5c99b9236a8db4cdc98f81a31fe14cde28093371ab154ae2318bbd17524adc21e8f5b1ec2198c7e294071e0a163c6e38dd51ba23f24a95858f1f8a501c7828dd51f9237446e3846317f24adc21e8f5b1ec2198c7618f372736389c14a8fb1184a4e6494084391116046472f8e4f1fee3a5c7948ed1204643847ce901528da054483a8c67213154ae81d952b23c63ecc742852506aa3e5c91b85011ab249fc2b18a1123ce42bc58f8eeaaa570c6c95b843d1eb63d843318ec31e6e3ca47c08eeb258a04c4a9587c9191e3b9492f8beeaa570d547674ee5963e326464d87c9000e37a48b981b3083a42aa633d1b713b13a5e2c78fc5280e3c146ea8fc91b8e478c7428355246e41d46ac94e79e92001a95fcbf91f8a501c782858f2422483c95f8127273639ca8bdcfc5280e439c565828b28994a065fc8fc5280e3c144148d671f7a5212a52d1311d3252929acc58f1f8a501c7828e0d273639cc6ee8c2b26b22ccc394912720a23dda706cfc518b23ec299cd43b259931669ac8c5926724d643f98eb91eed4ce699c8dbb18b220a43498c2526b23ccc7bb8c5703be492c5418ee698b320a43498c251dee494c68193591f8a475c72b86ef09ea00948e88f771f1a377c0ef924b0fe62a0c99685e91dce2fcc6038c5720fe371c62c8df11c1a246499e91f327fa4a02706d3c9234a43849fe8e0c98b34adc21e8f5b23ce31642bc8d80a67b4adc21e8f5b1ec23fcca7b5253a6b23f147d88c2524462a0c75c8f76a4472ff49114c59a56e10f47ad8f610cc6375c6e791e71da23bac8118c5921c13ae66148eb8a34b4adc21e8f5b1b0236748d24f739b4e3dca706ce25256e10f47dc8f1f1c5e25e47ac8ded246248cc0d18e0d191a494c021909698b3384c21e8fb91e3e3d646f680430346425a7acce2f12f2491a749cfc5280e4e6c71292b7087a3d6c7b086631d86475c782858f184a10e47498f591b663f24349888b150602348e48fe723a2316499e8fc5280e4e6c2c78f051b663f2462c91d71fce47446128f591d26343c8bd8e491f8a501c9cd858f1e0a36cc7e48fe7184a10e4349888b011a47248e38a830dd2539c74b8c671eed539e7e294072736163c7828db31f92309421c869311162a0c74992b7087a3d6c7b086631d86539c7e2940727364d4c61284390b1e3c146d98fc90d26222c37492b7087a3d6c7b086631d863cdca2c90e722b62a747f38a831eb233347728ac32a56385c7088caeaa572efc7e291d723a24adc21e8f5b1ec2198c5618f771f1a377c92583e91642333c7948d811dd64ff4661858d2a563f02a73d12f16424c3c7bb517ba1c2408c9e48d871e1e52649fe8e0f19863f6c00693eca67b4ce499e8f8123ce478c7688d811d0a408c9fe90e11f3a13d475c8da11f7230f47cb8d03190a1b8c7178df3198e45ec918533da56e10f47ad8f6128624cf46128fc5280e4e6c21c869311162a0c95b843d1eb6539c7ce902327923c3c9fe81b319c6323c00693eca67b361c6c08ff31b3a3e747948f0f1b4213d47088f971f724fdc48481a3191e3a040d98e6ea9cf4ff47e292b7087a475c27a8fb91c5e25e475c8c3d19fe491c3dc93ec9d73377c763c1df24954ce634993389b432dcc7625431a1c23fac811914729b64f246c38f0f16de3b140d993fd1c2e3e5c66f800d191e338a74bcc0b1d2e3f14a0387211eee377c92590a928622d6c6d090b0a61f377ca81c3e92495316621c86931586319c7bb4caf9fe63c3a772cfc5280e4e6c3498c25111602348e48e97239e2a0c37492b7087a475c6338f3320fe3b948968c3d1cae36f46f08459100a32bc7dc8f1f202a0d6c539861b21153f9e6128fc5280e4e6c21c858f1e0a36cc7e48693111602348e48a830dd23a4c71292b7087a3d6c7b086631d863cdc9a990e71fce1a247e294072736163c7828db31f921a4c6128439111602348e48e97239e0c9c54186e918162b2c62c94311bbe3dda7f3d45922b62a7436f8fe715861c849278f771f1a377c92590a91c8a0fa40ef8b5b1cae2c848a38f9d225e438470e8ccd1e3e3ee428b8e2f1bda422ca8184b098b33b945e18c5920a93a5e6d68f76a6174b149d58f0729262a7436f950d1fce398c8515307a6a6439c08b930699974adc21e8f5b1c36387c6c091e6a60f022c8ad4d739c3e4adc21e8f5b1f8a1f2400385c7191e3df48bb950d1dea3a047948d81198649d490091fd0b1a3e32a86c7c9191e3f148bf8f8c9f231f246478cc323d951b661292b7087a3f148eb8e570a6618e43b491d11f723c7c2cb86891cb614b408691cf28d931ae7e28c6a9b673f14a03939b184a3d6474992b7087a3d6c6d98f91258a)) (q (ReplayFast.packedGroup 6 0x4f0e7bb8689184a439c7e2940722f2310472d91cf064e19bc2c78f051ce6450489f8bfd28b24d4c82a86df1102452c7db8b9d0ae234dc60f8db91d2545e661291491bc63ddaa93cc6b258a3e748f3917ba0463b425ebd2b7087a3d6c7b086631d862c848d2912f286e4ef496293ed1d12497a5eccf7521692f3e5e7905517b22f5c1d34bcf97962f341d35057a0ae2f3c836535d998e3f02940d0751a42428a9eccfc5280e3c148738bf927b24a049ae917b06c646448e78fb1184a1a2472d85e918823ddc60e9526a2f73f14a038f0525024d749ec945926a6439c7a6917b22954a067e291d723a23ec47e294071e0a3ef494051cb9e923bd42b18ff09dcb3d642e35143a286451495b843d1f8a501c782858f1c56389c7dc8e730022369c93b552ba56e10f47ad8f610cc63b0ca95912ea8b34adc21e8f5b1ec2198c7618f3717565162728d143228a34f42c98e5121994a069ec8bf91f8a501c95b843d1eb63d843318ec31e6e3c149a990e70b1e3094940866f239e46447728bf923964adc21e8f5b1ec2198c7618f3723ca43749a99179278645e4940866f23224c0461293d917f2376495b843d1eb63d843318ec31b562e6c6a592bf17f2472c6e8939729a6483295fd12f1f02479c95f91e31dd62ea46b48e1506aa528295fd2810cde46445b792bf26a64f64873914b1b4636ac6ec91790dd23f14a039301249e45349a98b6f21ce452c5e3925b184a3f14a0392b7087a3d6c7b086631e0a163c6dd8dd1229254147398e2706aa35649e881a2a29b39ac8a68c411bc63dda9e1cb21284e44bc9e18f669dcb3f247729445132a31046ee91270d5a51648a552bfa7b24d4c87392bea2f34a04337919127b24d4c873917916422dbc95f92810cde45e459093751b562dbc9628e1f1c7a46449808c2527b24d4c873933718ca318c9628e1f24b62efc1aa8fab000e3d2494c8ca2a66f452c6d193371f8a501c95b843d1eb63d843318ec31e6e2c845b7935321ce452c5e392c51c3e38f492d8f050b1e36ec8a48e731c4e3fdc74b8f291dd606cc8f893d10f954cde92d86e91f8a501c33791912602493c9ec8bf91bb24adc21e8f5b1ec2198c7618f371e0a4834735914d1c82366c6e493371fed4afe9bb92bf22954f46271943ea6eb2fe49ec8dab184a37645cd8d4b16de4d4c87381af26ea118c274914aa6eb46448c58bf926ea413a8bcd2810cde464461293d917f237648bc8dab1736352ca9581af27a24dd45ca5179a58a496c9a49178a6eb1854907552ba58a496c8bccfab0f92001c647925f22f14a0661293d917f23f14a0392b7087a3d6c7b086631d863cdc8f290dd1e0a4d4c2c792812a564a049cc8c2517f23f14a0392b7087a3d6c7b086631d863c142c793751dee049c21c8e9d111604647e48e5f272e393c0d7925b1c4e4bac7c091e723c63b4474290231f2e43847ce90150a663aa49668bc127423d0c72a8cb2a6eb2dfc9ec90e71f8a501c620928127322fe49ba8fc5280e3c148738c411b3630947bb8f8d183a452472c84a9290a163c7e294071e0a39347e4860d24b64e5c72f92b7087a3d6c7308c272346496c95b843d0a66277c76785c7236e54348988e9913b24f247a594ff2195468e7ce8feb279240547dc8919122626f405a87dd234609948654c27a4b64adc21e8f5b1ec2198c761912f2932408c8708f9d202a3ee429989df067a26f49908fe52891521610b8118aa572c848a3942721c23e747b393491d2244bca958c2527b22fe47e2940721ce3934a4292231eee31046f19149128a4dd2a95cccd1f92309ca954e91a3964f0e6e893971aed4d269a98fc5280e4adc21e8f5b1ec2198c7618f3723ca437459094271ece2fe47828b97035e4f443119349184a4f0a9a4c7e9209d309e95b843d1f8a501c782858f1b9238ac7138fb91ce612a48a452eba56e10f47ad8e1f2a563e747f593c929b640547cb832b198a4bac85f552b9c3e496c29990750f92001ca868c8f22f233148f65375984a4f647bb8de324954f665fc91cb256e10f47ad8fc5280e475c782858f15064f647d88c251f7a4a049ba8a831f8a501c7828fb11f7a4e6461292b7087a3d6c7b086631d863cdca9594590a922fe49a990e71e9a1a2472d92ed177617a48908f7717361f4c39b8c1f0e523edc2b85375a3a2496c9ba8e5f18d64b144458f9d0872408c8a38f77273652641f48e731ba23f1c5578c26a6eb15247e294071e0a3ec47de8a8325024e649ec8bf923ae4dd45df89951e9a4ddc274920d23a2374495b843d1eb63d843318ec31e6e0d549a48cd125362fbc662925f1d223a829a4d2b7087a3d6c7ce8feb2a264054489943aa6eb2a0c7e28fb125024adc21e8f5b280e54ac7838f291da2408c7ce8f610cc63b0c79b92731e0a3ef49cc90e1202a04fc2a493011dd64f643979374a4b73f14a038f0506360a5481d4fab9f8a3eac7c653759f8a161c8428f8d01be46dc81053d99f8a501c95b843d1eb63d843318ec31e6e54aca2c854917f23764782935321ce163c7e493d91dca3754a229301132a4e6c97691071ce636ac5d28ddd16fa3712772cfc5280e3c142c78fc927b24f4aa95cfc5280e3c14a958fbd1f613eae1aa8fc5280e3c148068fab1d9d54ae5de8bab150615245fc8dd91f8a501c95b843d1eb63d843318ec31e6e475c782858f2602) (ReplayFast.packedGroup 6 0x4adc21e8f5b1f8a501c782858f1b02450c7e48e4d1ae642c42c78fc5280e3c148a18fc91c9a4f648d28b2117fa30948e58dc71d2639cc6ee95031eed472e9ec8d87256e10f47ad8d731f3a163c7e294071e0a450c7e48e4d234a3d847f991d722f247445fe8c25239633346e78f0f0eaa06cc8f88c8f121235828e5ce931ce62c847e291d71bba472c66d95031879472e7e28f8ca163479c6eb8e931ce637748a484a9229e02348e391c9274641fc854870d2161453e5fe8c25042e17a2763c1b323e135ce2c78fc5280e3c148a18fc91c9a3ae47bb5143a7b2361c87091a516424adc21e8f5b1f8a501c6c091d722f24744782925b228635cc76380071e9236cc7e291d722f2474492d93d9256e10f47ad8d811e52361c8a78f9d0a66472a6b9d03b1ae63f149ec92b7087a3d6c6c08f291b0e475c8bc91d1000e33949ec87c9191e469459092b7087a3d6c6ce8d811b423e5c2528ccb23ce4b149494ce59f3a14cc7108f49239535ce6b98fc523ae45e48e8925b0a6631ac767860d1f1935ce7ce84a51996479c96290770c1a3e327f3cd87256e10f47ad93971ace3f9a8e5d1cb25324b32763cdb31f8a4f648d28b211b0e43848a191d722f2474492d92b7087a3d6c8a78f9d0a6631ac83a4f51a4b64adc21e8f5b1cbe359c7a890749b672ff49ec8dc719964e5c6d9512d9f8a475c8bc91d127b24adc21e8f5b280e3c142c78e67225a311477b86931f92389c7638e5f272e359c66593331b02361c8f38f9d0a6635cc83a4ec78b1e3f14a038f05225a1a4c7e48e6723ae45e48e88ec71c92453c96a930b260e3c9a763d12d1dee2ff4749858f1f8a501c78286931f92399c8eb917923a24f6495b843d1eb63b1c5f08e631fce361a999ce631f554c2e9628faaa5ab3bdc5fe8e931b8e4b928a7d3d9256e10f47ad91a51b0236745908da1094a3e5c8f392c524be407c7d54fe7aa1a3e725f0d5271f55398e00385c71efa52f47844ec79b8e399c95b843d1eb63f146e692a71f3a361c972900d1f194a9e7138e67256e10f47ad8f61189a14cc83a80071e924b948d28ff31e1e1d547f852e5800e3df42e38fc1297b32eca5e512d9cce3f148eb917923a24f6495b843d1eb6501c78290e70b1e366c620878f1f9244b47bb8f8d0c1a4b9472f939724ea332c8118d87254e5262972d2e51c8a0fa45ad914725be3e746358ecf0f923e6c4ef9088a4eb332c7e28f8d0c1a4adc21e8f5b1ec2198c7618f9d0a66277c76787c9000e46dc6478f9b1efa2764a86927513be3f147c6833d210949d68979275198633f490090811a624c52a86d2b7087a3d6c8d28d812a1a479aa93d2b7087a3d6ca9352df8a661f7496f512d9f8a501c8738c411ace3ddc0ef92e4a2f33f14a0390e722f2165c2018c40a2f32ff46128fc5280e3c142c791790e5239cc8968d671d2636ec7638f76a25b2ff4344917921ce3f14a03872918824d4ca2c8acb229610e46128e5b0dd21b7c8e78a9d225a398c193858f1e0a39cc29693d9256e10f47ad8be1022e41c472b809516623f2471389ad1fce397c9cb8ccb2146453c7dc8f1f25aa4ef46c08d9d1b0e3ca48f3930b1f39453e8708feb20464f24a86949897c32ff4344935328b2439c8bc8acb229630947e294070e52310472d866f231610e43748be1229e51649a990e7295e4cca8a7cbbf0b1e3c147398d0f0a5a39649ec92b7087a3d6c8a790e11f3a3ee47178ce50b1e3f14a038f0522f21ca47398bfd1a1a439c620935328b22b2c8a586df0d12309472d91cf08722a748968e630a5a4adc21e8fb91c5e4f648d28e1913964f0c7498bbf199e3ca47ad8f610cc63b0ca4a93bd1f2552567e48ac31bae3e34775912f0b1a52528a7cbfd0d12439c7e294070e5231049a994591596452c21c8c251cb61ba40468be10cde462c8dd914f153a2efc2c78f051ce639649ec9023228e361ca6d95131da22dac79491e329862ff47cb85ab198e4e5c9938e931c6628841d35307a8b24adc21e8f5b1ec2198c7618f3723ca43749a984a50a523d9a9e1d3d9234a3f14a0392b7087a3d6c7b086631d863c142c78e5f272e39348978fc9277a35cc8514ce5a56e10f47ad8f610cc63b0c79b8ce51d9a2fba672d2b7087a3d6c7b08ce518ca318c9e191351c32068c8184ce59fe6339495653c3998e37bc641924116be3a82a61d4c326652f868a78a9d28b24adc21e8f5b1ec2198c7618f3723ca43749a98be117363d9c1a28b85043d45e63448bfd184a51647e2940726a6439c8bc8c411cb610e4374914f27864c1c5f08b9d22962a745e5878aa60f51648739353278652bc6128fc5280e45e47bb858f1e0a39cc5fe93d9256e10f47ad93071d2636ec6e3924b1c8a077c1f48b5b1642451c8d290e11f3a3ee471789cb1bda50dc7bb9307184a163c7e294071e0a45e47398bfd1d2636ec9258b5b256e10f41f4914721c23ee40ef8f5b1f3a4f6459091a50d12439c6208e5b239e0c9c21c8a9d20ae1b7c8968aa51f924ef47c95437a2962ef4a1b8cc72106068c1c98e991d46427c68f9006a60f51648739353278652bc3448c251f8a501c8bc8c411cb61ba49838f77239e0c9c04691bb22b245548a78439228244fc5fe93d91e0a163c9cb8d671c9a307c7e485711f6e22048369061177a2f5c5b585aaa0c3452c54e9061179e44b432c8b89242d))) (q (q (ReplayFast.packedGroup 6 0x501e7e28fb11f8a501c782858f184a45e4541944927363eac7e2940728924e6c21c9179150605c45fe8c2527b24adc21e8f5b23ae389c6d98f51205e222c34488291cce47447478f9d189a14cc83a8e6329724a9a731d3d91cc65432747cfc5280e51249cd8c2522f22a0c7a8902f08722ff44458e67035e393c6d993d91d1d3eae7e48e4d24453d46a248fc5280e4e6c8eb8e5f1ea2399c2cb91d11fce3eaa7a8cd67272e397ca248db31c4e3f14a03939b087245e45418bfd184a475c9cc811924f2393c0d791d11fce3d4481192eb29313f9e92d944927b2398c7f35449a2f22a0c5fe8c2527b251647e29407256e10f47ad8f610cc63b0c79b91e521ba475c78293530b1e39cca2484a91bca3f0c3c78e4d22853f0e7e48fc322f205c49ec925b247a3ba491e92b7087a3d6c7ce89df256e10f47ad923d1f3a31ac29990e124b63f14a038f05207645e45418bfd184a4f647b0866319964adc21e8f5b247a3e74635853324b63f14a038f05207641447e294071e0a40ec4de8c6b0a66496c3e491b71f36276498a8f8d135e4202828cecf0c1a3e32665d015133a1f8427693971996414400391b71fce3df44ec8f171f224a6c44192fd23f13ba68118d871c363ba45aa8d932a4e4e5ca5c8f0f06aa503c94c9512aa4f386c92d952725a93ba68118ed129b6516466f8f9727da4c348f34fc3a3a21a247e184030fc2450c8928ee91eee3e3472f93971ace454c8ab842d14d6307c6658fb724ee15c46d38b971642451c8d2912f21c23e7493390150e5e161c826900ea0a3496c7e290b11d9d48f62c78fc5280e3c1473994491bca12a48bc8a8302e22ff46129459256e10f47ad8f610cc63b0c79b91e521ba4d4c4148d6714ae13b43f08f7724c248f48288b090a7a454c3688fb725c615c46dc8da7172e2c847b38d772a5551262c78fc5280e3c14739903b22f22a0c5fe8c25256e10f48eb93532892399c2018c4718961e3c8e88fc92666399c95b843d1f8a397c6b392df225a4adc21e8d6725be4f649cb8ccb1cbe3d6c3e48fe71f364b548708f9d1f72277c17d9004a6674ccc41484ed0fc23ddc7c681df24c22c2429e8fb70ae22e6c8a38e2106aa43847dc90151c56178c4de891319e2319c865533397fa45e45418c25266613b44ce81af1c9e4adc21e92df27b23d6c7108e8f21c23e747dc901518d638ac4de9075236e276499054498b1e3f14a038f051ce6450c6b3917915064e642c78fc5280e3c14739903b09f630949ec9459256e10f47ad91d726a6439c72f8e4d1f9251249cb858f1f8a501c7828e4d1f92332c95b843d25be49d42c78fc5280e3c147268fc924b64e5c72f92b7087a4b548708fb9202a38ac4de8f51236e276499052759b0e3f9c8708f511c563ee2a24d1d10d121ca47bb8f8d1bc6307c30691251dd2455c2168fb70ae22e745cd915b1642451c82b91a521c23e7472b86f11f7240542c38ecf135e51243e44e8f9b0e536c7cb8cc719be3a3ca745333a56e10f496f917902e24f647e287e11f1a18349998007236e3df44ec927527b24adc21e8f5b18d6549c7ce94b92046361c70c8f0f142e47e293ad27521c23ee480a89bd264149d66c38e1b25aa3b7c6c394db19be358a999d3d9256e10f47ad8ecf18d63fac7ce8fb91b0e38647158cf0a25b3b3c858c60d1f19450e8bc8a8317fa30942f48f771bc6453c8948b5124c151267cd9448a5ab408c96a5179a7b23f14a0391d71e0a163c8bc91d122864ff48588e5f272e39347e48e1b225a4ff4999512da07644b42c78fc5280e3c147268fc91ace4e5c72f93fd24e944b681192d4a1633f148eb917923a2450c9fe8bfd184a5164a0392b7087a3d6c782858f21623f2470d912d1ce63a4c6dd8db918822f849d1930b25ca4c1c7e291d723a2163ca038f051f92386c9fe914528b24adc21e8f5b1ec2198c7618f3726a6439c008924b25e64c3461e8e5910a233fca23914b03461ee45df8cdf17de0d5494c5307a28e3e746358faaa6174adc21e92df1c4e386c9fe8fc525ca33c47c64be19882163c7e294071e0a44b473990b11f92475c8bc91d122864ff45f052d5a932330c8f78c8f001a4fb2a2dc4a928b52f867318be09883439c7e29407225a31042c78f0521623f248eb917923a2450c9fe8e4925aa4c2c9838f26a25b44b46f18f76a25b44b461291491eee223492550b1a25a2ff46128fc5280e439c8588fc523ae45e48e8914327fa33248968bfd184a4f6495b843d280e3c142c7866f23223b847e291d722f247448a193fd17fa4f64a0392b7087a3d6c7b086631d863c14873858f1cb2494c6ee8c251eee223492552539ce6310474992531b76371c6eb8dcf1ca2343c72c93fd184a4adc21e8fc523ae330c9f6800d0f7250c468192471eb238b47dc8c3d05fe492a728d12f23ce3b4477590230eaa3e74a8588cd1e92152c4ef90929dc34f247398d0f1d2636ec6e38db91b9e3b8466193ed001a1ee4a188d031eb23ee47288b5b002230f45908d729dc34ff47e29407256e10f47ad8f610cc63b0c8738dbb1b8e375c6e79149225e479c6208ed11dd6494c81187551f3a542c46683931d4647e434193a123ce51147708e1929424a6a858c5e924463ddc6208de3249625149e44d739c5a3b8a9e4cddd229150c687094311fb64f228a1d12d22f22ff461293d928b2) (ReplayFast.packedGroup 6 0x306c83a90a325020cc489e8d1f2949402e7158393236e068c60d8bd320ea428c940913d1a3a347c80594a51dc714249a04bd38f2a1a5c9a04ce9a46e158c7f8549da46e158ca8e949d16aa364c7f8549da286158c71092c921c23054a84843d183635e461d8c3723f23f044858cbb1cf239cc7f881a3288e52f437194d118a63ee294dd4cd1c423054a84843d1eb63d8433192cd25363ca4665949d228633a46318c65226a1ee49ae8d6299d3533460a9509087a3d6c7b0866325364b347948ce917923e5a665cbdb182a3ddc6ec8dd126992f266b18249069e34d2a1acc151eee1d2c6198c2f179250d2674d1431c424b2460a9509087a3d6c7b086631836331c7e08b551efa3d5c6c98f5d19d22f6c6c48b731ec63cdc8f290dd182a542421e8f5b1eee1d2c6198c2f1b9a4d346059273199639045e98d4720fa3e7449b84a51ecd332e6e68c151eee1d2c6198c2f1c9638dc7f84ce99dd64de46748e271996285c87f4ce996aa3d748a18cc919e24d046748ee29e03373460a8f770e9630cc6178a3d11463cea67dc55127e5332e6fc8e290fea4d0467a8d54a6f3306c83a8ecf1c4e04c487f4ebf991e1f243e58ee91be2388460d8e2b1bda3afaa66cee91be2388496490e118363054a84843d299a4de4a8e948d258e332ca669379291a4b1c7748e2125923d8c79b8c152a1210f47ad8cfb299a4de4a468f292a3a3ba47108f631e6e3054a84843d1eb63ddc9ea8f01191e24243e490831c1640ec83a94d1228652cc6c04f01982a542421e8f5b24be51f47cb8cc308c6360267dd2ed19f63ba471092c921c23054a84843d1eb63ddc17487f7186230b429690691fb217c45148e451f3a3c7c7808eff1efe12c4714908b0a2e4d02780d25f28fa3e5c5f9823f26d933ee7c78cfb1e523ba460a9509087a3d6c61d8c37183635e47b18f770fee389c7148e73268239e4306831b1d9e1f24647925f1f2e40945cb8fe7035e3cc4a4e8cc328f933ee81d925f1f2e33ec7948ee91c423054a84843d1eb63d843318f631eee1d2c619947d1e0247c46618eeb1c7636048128dcb001641ea67dc62f1f39332e7dc8e2b1bda332c3e58c8f0f923afe83a90a3250244f47128d1f1d7e0cc4a524ccb9e523ba47b18f37182a542421e8f5b1eee1fdc92f8f97172e332c3118bfb28fa330c6c08fe7296206bc8274ccb9ec640929b6cb97111253f27bfcc1b0f96323c77f87c9096241d48519281211633e489e93411a3a3dfa9bcd4cd16423ba471092c921c2306c7b18f3723ca437460a9509087a3ddc742938125b2478c6528ef51e520f540f4925f24ca4de47158e271c523ee487f934126da18346658f8ea6f33054a84843d1eb6306c7bb90752502450c87f8d81052a118c9bc54cda59243847b18f37182a542421e94cd25b2433467d8fb8a99b4b247748e21182a542421e8f5b1ec2198c7b18f37299a3ca47b48c152a1210f496490e118a633ec7dc4f699f1e3da498a903b24be51f47cb8cc31b024094a58952d0e4e3bac7808f9ca6f34de4a6850cd982a3ddc1748c31185a004442890cca62b388460d8d79187630dc7058e271c52420c7399341072639e48db90518c1a332e18d8ece9e033ba48f8858d13be3c049a0503b98361f2c64787c918d741d4940829522793ba65188b39268133ee6f68e2b1c42306c841890903460e4c6478df5236e47c485191e919f64d02629cc151eee0ba46188c2d002214b48664ed5982a542421e8f5b1ec2198c60d8f7715e224240d18c8f1bea47b48f88cc3036636049948eeaa99b30547bb93ab259a48dc7b494d126f220347cb8cc529993da691b856325923054a84843d1eb6306c7f889090346323c6fa90a724be3e743938f96a593306c60a8f7716f23b7c8118ea72a6a4b246d58d6f1ed23b546c38dd9269a37446e594991e1e06cc3aa8c5320463a9ca9a8b791dbe4b246b78ed51b0e36ac60a8f771bb24d346e58f0f1ba252640d98ed11e52542421e82e9186230b472b83550e5e0574a688d332656409c9d58fb91e8a48f47f54c539fe224240d18c8f1bea47c291ec7271f2d3b568a190231d4e54d46d58f6916f23b7c9648d6f1da23ca476a8fb31e0e48f466385011f82003474590bd197e32f4629523d9a9a31528a1cc1b1af230ec61b86f10cee4dca7fdc75503663fec6714fc39be2331c6648ce31e5a1f2c75789ff1bcb490c87a4ed5a0463b447948b791dbe3a9c9648d6f17524eaca6b90231d4e54d47cb8ed519860d3ca4c4ed5a0463a9c7688f2917524eac6f58b791dbe4b246b78fc1001a2d546478d931ac63b52a6bcdeb1906331c7e0800d16aa3a2c6c994d721793da660a8f771b8e386c9a68dd91b0d4bae61d8c37183635e49758e271c5239cc9a08e790c1a3da476752eba0ea3da672b90e1182a542421e8f5b1eee0ba461883550e5e0574a688f9d1f72295c2968f689fcf30548e98f5519b630f280bd40715e2405aa86d00121654a9e70a813120ed329664d8c991949398e64d8c991bd131fe63f8c7b226d43b66318c6521d931366708e8faa123d468868f8ca64b4adca848c1528963fb499290011e0a4a348594db396d6478c742948ca4cb2c8464d8c9924c94f662c585971dcd3eae34b8795264a3e32a24cec3280e05d47948f8129723baaa96d40715e254b2a75cdcb045a53aa8bcce67287d)) (q (ReplayFast.packedGroup 6 0x54d661f8b21292654d4a8e8c1b1af22e8494a8dd51dc63054a84843d1eb63d843318f631e6e3ddc1eb8af1185e30b47f3811f20fe48445e690651cbe02dc55994b329624bb472b95051f3a3e3ca66925f01de1f2c6478eaf1212005499790be987f376460d8d7917424a546ea8c151eee36ac5be934ca7f301f46b24ee39dc64fe47718c3f183635e45d092951baa2fcc7b18f37182a3ddc5788e8523c6332c8538da91d0a478c7948c1b1af22e8494a8dd517e63d8c79b8c152a1210f47ad8f610cc63ddc5788ba9178645ec6d18fa924222c8427b8b851f1e068c1278f0317e24092853d271179a047c7f353f996e630fc60d8d7917424a546ea8bf3182a542421e8f5b1ec2198c7b18f7702ea4fe460d8d7917424a546ea8dd9182a3ddc6d58b7d26994fe659092c7225e35dc05b8fe697e354b47754c3f983635e45d092951baa37645f98f631e6e30547bb8af1198a3f9c08f9211179a30fc9388bbd1786118c9a68dab299930fe60a8f7715e2306c6bc8ba1252a375408f8bcd241a48446128dd91ec63cdc4ac8c3f16e636247cb8b97035e118c08c92ed1e0e44146d59025134e2fc2771cc152a1210f47ad8f611836361c6c08ff31b3a3ca4a468ee31e1e4fe4794948d1b56306c6bc8ba1252a30547bb8dd7214e3ca4a468ba91f4a4eac6328d63183635e45d092951bae3054a84843d1eb63ddc1eb8c2f185a3f9c25280b71f3a419c83f85511cae240c733943b1f1d429e5f68f06a7f3479c6628e111f2e2e6c9fc8d4d29194fe67d28f070eaa4fe439388891f3a429c7c74bed9816368c9a64ee39e5252346d58c1b1af22e8494a8c151eee373c7718c1b1af22e8494a8dcf1e522fb46058f07286a4fe4a4c8f0129ed3b8e5be934ca7f330547bb87f7198a3f9c78693f91f2d2e0e48c91f0979b2f3490852c99c42057483a4ba197422df4964529ba4be2fba7d2d1e31f4a4eaa5d0d2c91b722e84963929b182a542421e8f5b1ec2198c6d98f2917063baa5c2cc152a1210f47ad8f610cc646147b18f37263e44cc64a9380970730547bb874b186630bc5c18b84a58f3d8c79b91e521ba3054a84843d1eb64b1a94dd2c917423d8c79b91e521ba3054a84843d1eb64a6c7718ecd1fa13b8e77191e925363d8c79b92c922f649cc5d98ba123ca437460a9509087a54648708fb91b4e3d9c6d98f5b1ec2198c774912f1b723ddc5788e6722864c545ff8bcd27113b8e7718fd91c2a41d47678e291ef13f465be92c79ece4a149634bcd979a4832774d29b1fb238549648db91ec63cdc60a8f7715e23ba47e88c8f1d7e4de4a45917b1cce450ca689273262a0c449088c071fcd3f46774929b25922e847b18f3723ca437460a9509087a3d6c7b0866324be47a48bd8fd125363b8c70a92c91b722e847b18f3723ca437460a9509087a3ddc578917b24e62ecca8c90e11f72369c7b392eb1b66450c81294ed26293f469398f97177e4e048c28c9525033f4c6b751e99dc63f6470a92c91b52306c71591e920ea4a0485182f5135243f41988fd11a3e427294dd2c916fa2c8276acc152a1210f47ad8d811b3a3ca47cb93ab190629f4a284ecda59236e460a9509087a3d6c7b086631ec63ddc0ba8e5f1dd23f9c8978c031aed3b8e0038f491fb238549648da9210547a67158fd91c2a428c8f48f7991524d027ecd2c902ba45ec60a835529a2016c0ae8e5725922e847b18f3723ca4374a84843d1eee1b2c6178c311fb23c7c7dc8da71ef24bb27ecd2c921c2408c7538b7d2a6945ee5d08f631e6e479486e8c152a1210f45d68da31b4a3d9c7dc8db321c245ec794548b98360c6c14a90fc97a7478c7428e95a9263a52629c6e3287d4c5660a9509087a3d6c7b08ff31b3a524c9564b85970a41f2a66cf631e6e479486e926517dd4de66478eff26f14b2696490e11ec63cdc8f290dd182a542421e8f5b1eee1b2c1748c2f186230b4a668e5700b60d54397815d1e3e53447ce8fb920d2409c1a883cd16424bb4a138f79976613847b383e51ef15336a668deb1c42420c96494cd262a524c5908e2121c23054a84843d1eb63ddc17481a318a62f4c7ce87270b7a3e5c64194511cb23f64a454c53872646dc0d189092592533498a9493164237ac71090e1182a542421e94a129a2314c7dc8e2b14fa47a4a528ee321454c56a668deb192632547109315164244cc0d19082a6f31f249bc53159d0a478c79494cd1bd638847b18c15262a3a148f194cd1c7a332c8a192c9182a542421e8f5b094a3e7496490e1182a542421e8cd129a2314c7dc8e2b1d994c567c08ee9210624240d18393261246dc98a90251daa5342a66ce21182a542421e8f5b1ec2198c7b18f371eee533494d8e8527024b648f18c0b1e523e046658bdb22864d346e68eeb11ea1a0c8fc8b551b263fc294dd29b182a5334a4e8ccb27564b248709509087a44c4866951ca26344c47dc4ccb9ec63054a84843d1eb63ca47c08ccb1b014c567108c1b262a31aa898d29b259238846748a1103463a648988f49293a54746d592370ac6533460a9509087a3d6c7b0866318363d8c7bb8e2b1bda402c7ce872716f612947cb8f812932479c28093ab1fe6302c9a68dcb1dd640ec7bf934119da427c8508d6d182a3ddc72c897922120a2ca684d6d9fa243fc58f8d6c9eff33d4679916aa07738ac1c991b70346) (ReplayFast.packedGroup 6 0x330c70b94fb1f1e306c6bc8c3b186e3a6c61f8cc3001a3a2ca398b551b26003461f8cc31c2e53cc60d8d7917424a5460a9509087a3d6c7bb82e9186230b47cb92f71d4e2c847ed902327ee43847ce8d331f7213d46d390269d374fb477e93738af24dca97bd2f729e63d8c79b8c9519362fba97bcc152a1210f47ad8f610cc653cc7cb91851ec63cdc8f290dd25ed53ee60d8d7917424e74a7d8e9b23ce3b4481190e12a523d8c60a9509087a3d6c7b08663225e2c8461f8e190d124a547bb895905d23fe4612939927062ff480a8fb90bd21df472f8ab31cfe3e7274dcc3f2a52331c70c86891742306c6bc939d1cba30547bb89591d3654a461f8cc71742306c6bc939d252a3054a84843d1eb63ddc1eb8c2f1da2408c6c18f331cbe2acc92f8f9d1d5e00547504e9b9e1a32146128bfd1d3637c461f8cc917421f2c6478eaf001a0d4c9f68efd20b634746f24e9b9d3617a2a94d4f31ec63e5c74291e3204a53cc7cb8ea72046438474291e3187e38643448ba1183635e49ce92951ec63054a84843d1eb63ddc4ac82e917fa30949cc85e9202a397c55980b71f3a3e042c395291cfe1f2c7dc8b8527062c826c1cc3f1986438470c8c1b1af22e8494a8c152a1210f47ad86ef13123e746c18fb8a9f7306c6bc8ba1252a30547bb83d7185e30b46eb80b720fd53f65cb94fca9e753cc6dc8da9183635e47b18f3729f6509c7d292c71b663ca47689023187e38645d09295182a542421e8f5b1ec2198c7bb83d7185e30b467482491f3a44bc9a08cc328fa323c484800d21064fb472b8e6720c953ce61f94fb183635e47b18c152a1210f47ad8f610cc653cc758912f19863cdca138fa5258e36cc7948ed12046438470c8ba1252a3ddc1748c31185a18bc7ce934128fa323c484800d111a40c49f68efd1f7243f483489890af23e3a758cf631e6e53eca138fa504924b1aa79cf631e6e53eca138fa5258e36cc7948ed12046438460a9509087a3ddc1748c31185a53cc7b18f3729f6509c7d292c71b663ca47689023182a542421e8f5b1d623d8c79b94fb284e3e949638db31dbe2424647952904923e0276fcedf1cae306c6bc8f631e6e53eca138fa5258e36cc7948ed12046438461f8e1917424a5460a9509087a3d6c7b086631eee1d2c6198c2f20623fc47dc8e370b263c7c0218eeb20fa2d148124eb19d623e72a79d0271f7253cc7b18f3729f6509c7d292c71b663ca47689023187e386460a9509087a3d6c6618ce91b063e72a79c2491f01360e9a08d8328f933a67b18f3729f6509c7d2862f258d3ac67b18f3729f6509c7d2862f258d54a661f8cc3268251f276fce57183635e47b18f3729f6509c7d292c71b663ca4768902321c230fc70c8ba1252a3054a84843d1eb63d843318dd71b9e44bc7758cc3268251f4647890920623fc47dc80430b263c7a7d2cc3f1c3253ec60d8d7917424a5460a9509087a3d6c7b086631ec63ddc4ac82e9186230b47d28db91bae44bc6618b7921c21c9c5bf8f9d268251f46478909001a3f9c60490311f823ee473381af184a409c0d685e896f32de476f94db2a513e96a7d8f631e6e2fb493995191f4a2e4c61f8c152a1210f47ad8f610cc61c9c1a78f9d225e330c9a0947d191e3f9c0d7800d187e330c70c8c1b1d6233a44448efd1f1e15e487e4ce9982a3d8c7bb87f7266a4092758cc3f1c323f025f6cdab182a2fb47bb54fb96420d3c39394fb187e306c6bc8ba1252a3054a84843d1eb63d843318f631e6e3ddc1eb8c2f185a38646a692d927563ca47c08ed11986408c7ce8fdb121200348768eb10d0633a47e08eeb1cae399c6e79064a9f72c8461f8c1b1af22e8494a8c151eee1d2c6198c2f1c3237ac5be8b7f0e4e0d3ca7d8c3f1c32306c6bc8ba1252a30547bb82e9186230b481389891cae52847c754fba9f62c843938c152a1210f47ad8fb929e6408c8318f9ca9e72c841a78deb187e3864a4c8ffb29e553ee8708feb204652646618ffb29f63f6c7878e411212373c7258e371aa553ce6618c871bd638646488a7d28ee47ac46c87b929e530fe60a9509087a3d6c61f8d811b3a3ca4a468b7d182a542421e8f5b183635e461f8d9d1b023ca4a468d8721c23d847f98ee317424a549a68dc71bae373c8f38f0f262a2ea47d992370ac606cc6a88c8f121243347dc8ded1aa54c5660a9509087a3d6c7b08c3f1fe6306c6bc8ba1252a4d346c08f2923c635a46e38deb1b9e3c3c98a87551bae479c0d98ee31aa2323c4848d52a68306f40159340a69b3f9c60a9509087a3d6c61f8d9d1b023ca4a468dab1eee4d346058c152a1210f47ad8c1b1af230fc6c08f2923c635a498a8d9d291a361c8708ba1252a3ddc1eb8c2f185a332c8338e571daa3054a84843d1eb6306c6bc8c3f1b023ca48f18d6917424a546178f7707ae30b498a8ccb20ce41fc4818f8f1cce334276acf9d094a13d439391e71f72387476a4ccb987e361c60a9509087a3d6c60d8d791b023b8c5d092951eee0f5c6178c2d016e0eb455991e720ca3e7470e8e571fb6242494c4c3f983635e45d092951ec63cdc60a8f7707ae2bc46178c2d1baa30fc7f3811f180e41fc9088bcd1cbe49c45e18c3f1d0a478c60d8d7917424a546ea8dd91dc630547bb934d199636aca3e8b21170a1f2aa9aceff0962422261fcf63187e5234a9a8bf92049))))) (q (q (q (q (ReplayFast.packedGroup 6 0x344c6188d5b1ed64dfc71091ab189a10f46828d091f72528c6f68d990345414e6878d131862356c7b5937f17da2c842de8e21235611ec9ad8a6701ea313421e9053094a391c8f38ed1204643847dc8ded02ba484c6838d0915fa4234a919094a4273c7c99f8c292476378c7398e79021a41b472c9212a52b3ee46f68e211a0e3414684815d2146171c6ccce9920360e148504f6b9a1e344c9ad944b267d2fb66188d5b216e38746878d132a6231346838d0917da397c9b593dd1cea3dac6cc83a3252a438478f94a315fa24245088c8f1f1247cc63c908ca52b408ca7b4d999862356c85b8bed1cbe343c689936b27ba3daca988b211cea4d6c4ac8c2508f63b9c70e85bd2356299c626843d267e48ec6f18e731cf231748368e5924263ee4870902329ed484e6f6921320353dae8d58c311ab6313472b805b02ba36647b54bed9862356c85b8e1d235631346838d0523da323c3e490a320ee395c02d815d1cce3dac6cc8bed26d536665908c4d087a3ee487090231da23ca48f194db0b7a11ec6878d1326b6299c07a90530e4e09ec99f8f971b3230a491d832b1bc639cc73c810d20da4a5472c9327275542de23d8d0f1a264d6c4ac8bf326d630949ee8bed0bd146ae99f8d0f1a264d6ca40936aa8bf539c7f8529b9c42341c68290a30f92323c9848e632535506e3dc93eca47b4bb4938923c9863343c689935b18620d549bf944b267d30c66878d1326b630c49bf944b267d538e6878d1326fe4d6c5788f7b242935765908f9724ca46145f790d5192a357290acdd5180a30dc5e69214986330c45908c4d087a3d6c71094e318622c84626843d1eb6506c663945f26d6171c4148bed1d024e548d5541b9c4230c4590941b28be1f240038f491969538ea7187c9000e4c2473193111ec2198c7618f370c5e2fbaa71cc4d087a3d6c6878d1326b625646838d0521463e6472f8e670eca4dac6128829272a17a46048ed71f2e3fcc75351ab9b023ca265accb51912420aa2fce211a0e3414a2f8f989bff4cb49b54cb59d1637a463dcc7b18fa42f2a2fcc4d087a3d6c6878d1326b62564733936b184a20a45f685e9272a2ff46c08f0c9863313421e8f5b1a1e344c9ad89591ec2198c7618f371862517c2528727196a37fc6f593ab25b23ca47c08f97198a46ac6878d1326b6512c99f51aba6fe506c6c091ab1cce4dac612882917da538a8d5cec327563e0479b92d91f2e33146838d051f321f247459472a837341c682941a996b343c689935b0e4e1294a2f8c31189a10f47ad8f610cc63b0c7248af1196a313421e8f5b1ec2517c6188e491a16341c6828ce119ba3884841890903460e4c8d591b721463e6472f876526d642dc41493951be23fcc89c8e23255932d665a8e191c2638748f38d811dd63dec9808ff8996b3b0c79b8d0b1a0a338466e90831212068c7458c8f235632d489c8e2327564b647c08f972072497a65acdf1196a32f47c08d7926d14f16088901b0a263d2494c545f9a1e344c9ad835526fe512c99f4c318b7a39246d184a50e4e30c4a2f93c5049e313421e8c1510a23ee29e2d0e12046361ca6d93c518aa5264a3c9236a8bf1c9c5d485bd26d620a45f6933f184a343c689935b12b2351491d8de31ce639e4817945f189a10f47ad8f610cc63b0c8128fb2a8373c243b2941b16a930c69b58829272a2fb60a0933ea32f001c7a487c91cc6158c7f853959a1e344c9ad8959184a301c9ca85e918a242761118ba0a8bf313421e8f5b1ec2198c761945f189a10f46828d090ac64bdc7f88c550346438474c8fb90bc637b484e545fa8be48da7bdcd0f1a264dfc8cb8f7aa5ef158c2808ff112123a2c1b38c8521853056626843d19c23e3472b8355049e362c7dc4f639dd63604231952ca52b41c45e3906c974339e473954f3870a50fa62dd40715e240fc7a794451cf13be62808c851f624dac81f8f4f1cf23d548e883671df23a2c861544399063ec49b58f4f1eaa4744441836728854ea678c8fed2752306a952cf610cc54c166868d131cf94d9ea03895926cd319e6338ece9e0b3e748115531aa623c129b2d3651e0940767f3901d260a131c609501d8e7240742c792a51ff94e6e7f3939a9ef73dec78254899e0a22243c09488a07b3f9c81e4e759e0a3f9c73a54dda9ba3c12944cfe725114dfe9bf8f049f7b3ef478254179fce505a9ced39d1e094df67f3937ca8173f9ca0553dda7ba3c1273ecfe71cf93ffe7ff8f049ce739cc782511b9fce446a60bcfe7182d45767f3915ca30f3f9c8c3511f9fce447a81fcfe7207d366e6cd8f04974b3f9c5d2511d9fce4472890cfe7224140ae7f3902aa5174a2c7824fc99f923c127a7cfe71e9d4a369468f049d37316c74d4ef98a4a193477c53739c4e340c271922e986f37546029210a0d71b7c83588ff20e14ace356938d9bba4e328ffd1ff0a4a4aca61dc5f128393a6e3448e5a9fdb3c149468fed200242ca61fccc71d4131a678c92f318d1306e7f393049e0b3f9c3d48f049f1f356c89e535b9fce4d6aa7dccc71d413f9e7f394fb1f1e306c61f8e9b198e401c0068e8b28e535e61b38d70983730fc60d8d79187630dc23593729d3753ec7c78e9b29e630fc60d8d7917424a547b18f37182a542421e8f5b1f2e4bdc7428ea71642478c8118f811bae12945f68f9d25b23864a774e9b987e) (ReplayFast.packedGroup 6 0x1cbc0ae83551fd6356ca8a8fb89d03343c689933f13624dfc7108e5f22fa341c68290a3000e171c7a48e811ab24a64966501fa356313421e8f5b203e3e7481194f6a2fb313421e8f5b1ec2198c761917d20494f366018c251a1e344c9ad89590d124f342f4517d9e5245f46878d132356313421e8f5b1da2408c7ce8f610cc633747758cb7203e2e849bf517da356313421e8f5b1e523b448118f9d1ec2198c7618d131a1e341c6828f8122fa3b448118d091c7646ac626843d1eb63e748ba84b11a8e45d42588e132356313421e8f5b1f3a3d843318ec31e6e33843ab8683240e1a0c3ab8c792451481e90391a922c224243e08d5329f632246f593811ac5351e6a38c4d087a3d6c7b08663179246147098d0b1a0e39a464d88f51c7e0ae48248de9142236a2734cc4d087a3d6c7b08663179246149428e851d863cdc8f290dd27023ea464a8bb11cd23f4c6b78755194538ee6848e3b1c262fdc8d58c4d087a3d6c76890231f3a343c689935b02ea341c6828ce11b0237447e38e5f274e4dfc39790a30f92001c8d48f49240e1d547f8517da8923bac72f93a726fe388439790a30f92001c7ae8e8b1e9245f48778d0f1a264d6c5789301213a4daa877cd812532331c65a8c7b18ca3564877517d800e3d24626843d1eb63d8433191972532412a5d0d36b1742343c689935b12b22ff4612933f1362377ca278b510bd132de626843d1eb6343c689935b15e2330c6c0936b213a4c0266ed1ab189a10f47ad8ed120463e7470e8df121c23d843318ec31e6e343c689935b15e2342c6838d0519ba1cbc4c7901f214632dc66187c9000e36049b58c8f22fa42748f88deb1bda06cc7dc929b1cc652c49bb93d524e533766878d1326fe33746878d1326fe313421e8f5b26b625645788cc31b024dac7bd94451cf239cc99f938d1362453a66eccdd1a1e344c9bf90092356313421e8f5b1da2408c7ce8e1d1ec2198c7618f3726b625646b090532356313421e8f5b1da2408c7ce94cf1ac223348048e1d1ec2198c7618f37191e24240068bf529de2fbca718d811cf61d5c7f84bf5991e00341ea90490f9646ac626843d1eb63b448118f9d299e358446690091c3a37c47b086631d863cdc6878d1326b625646858d07215a322c8998c9517de2feca718d811992401c63f8e6717ea1d744ff936b1f7606bca025053a8fa397c9b594ef17fa2e8461290530bd133766ad8d0f1a264d6c9f78e731cf2343c689935b12b2337474d936aa0a706bc5f754cf9c3a06cca678ec120a5358670e8c9b193223d46b08909191e533c6f45009a356313421e8f5b1da2408c7ce8e1d1ec2198c6878d1326b62bc4662901f26fe40248d58c4d087a3d6c76890231f3a331480f8d131a1e35a46a38ea1190a1544655820927e646cc8dc905a9ad3343c68991ab189a10f47ad8ed120463e74662901f1c3a37c46b48cc91a16341448481a31b263a2c89c8c7b191237ac8774d699ad223346a88e9f29f535465668c850aa2416c9f94d69998a387467092991fe235a43e0801504123a2c8b08eaf1d4643b46a88e7b0eae3c526b4ccc51d4140266c08bf91baa3deca228bcd260239e47758e732012343c689935b15e2511473c93ef1ce540266ad88cd201235a497b88f51ac232945084d69989a10f47ad8f610cc63b0c79b8d0f1a264d6c7d492b31ad1407e70e8d071a0a1cbc4c790a3203e47b29e6c519267d328e63c92289cd30d3c1248e6897932f247cb52299642319463191ab189a10f47ad8f9d21c2343c689935b05d236a40d18d93226a51dc6f58c8724523ee472c866d070a369c00894dd210d36a65908e132356313421e8f5b1f3a43846708f8d206253147f8950b1f7236a472b872f1ab600442968d8aa2eb384c6858d0719c245cc7a49175240e318c63287551c7e1a0c6518deb298934265fb8ed12046343c689935b02ea34247098bf72356313421e8f5b1da2408c7ce8d071a0a1cbc9e68e131a16341c3e480070b8e3a2c8b991771aaa414c8568e632612322c89991fb1dda331c63d4eed989a10f47ad8f610cc63b0c79b93811ac547ee7318d1323f54f367cc90a31cce397c9b593cd1dda3602684d37f1bae4cfc19f8d771bbe0cfc8d58c4d087a3d6c7ce90e11a1e344c9ad8d051a123514624944f1f724c447228ded13964e3a776d36b184a3bb29e6cbf71a1e344c9ad895915e205d46e8920d1f8e2abc99f8c2911153bb66878d1326b625646838d051f32428c73387651cbe356c776936aa0a7342c6838755215942766898d0f124242725d0cd131a1e1a4c3c78ba09ed7321c91451ab989a10f46898d0f23563dac9bf9053279a408c61890e11cbe4a52618d0531a1e344c6188d5b1ed64dfc71091ab08f6313421e8f5b1ec2198c7618f3726b625646858d071a0a408c8708fb91bda057485b8d0f1a263dac9bf8e2126b625646838d051bda057480d8f991cce37fa85bd01b1f322fb47338df1216e4dac61293950bd23fcc6048cc921ee3c4c9848e63072632d45f753cd9d4e3b44a4993cca037341468485c71d32406c1c290a097db313421e8f5b1ec2198c761912ea0a7343c6898c311ab6414c6878d131ed64dfc5f68b212356313421e8e5f094a479c7689023252a4382829d05327ba4daa829cd0f1a263dac9bf8bed1642414c25291e71da2408c8708e571a1e)) (q (ReplayFast.packedGroup 6 0x3f147d88d671806163c62c8e0d1f922fcc9ac92cf2679366e6c08f0ca59f4b149678c8f001a4fb299ed407256e10f47ad8f610cc63b0c7fc4c5998b2386474894072679316674892b7087a3d6ca038c591f8a3ec46b38c03256e10f47ad8f610cc63b0ca038ff91ace366c815800d1d163f147d88c0917e64adc21e8f5b1ec2198c761940717d632fc4ff902520052fae6f88cc91ace00347e28fb118122fcc95b843d1eb63d843318ec3280e40949f091e3190a2faa62ccd811e19400e8f18e851ae23e5a815cbf31df9359e7e28fb11052359c61292b7087a3d6c7b086631d86501c9a990e70bd21ba4541924d2056163c7068fc91f8a400ca038ef7256e10f47ad8f610cc63b0c8eb8c590b1e38347e48fc51f6230946b388290bd24cfc70d9353280e1ba49268a8326b24adc21e8f5b1ec2198c761945922b64b148978f811642478c7628d4b1d0a302c7cb94d72755456e2c78e0d1f923f147d88c251ace20a42f4933f1c36501c77b8d03239e0c9c9a986e9249a19bc9ac945921ce456c2c78e0d1f923f147d88c251ace20a42f4933f1dee501c9a986e9249a2a0c748935928b2439ca578bd70b7a352c6de924b26392f5e71392b7087a3d6c7b086631d863cdc8f290dd28b22f5c9339410a2b74d5c8ad8c0b173a2b2c69b8dbf232531668e893fb258a3fe2815d02b1bb6352c590902517a5400e9a992b7087a3d6c7b086631d863cdc8f290dd28b212942948f66a6af389c36f906b20aa395c72c93569a973f147d88c251b562e6c6a54e919f8a3ec44148d67184a475c873858f1c86376460385e90dd22a0c33791cf1d22400c62c8fc51f6230946b38829180e17a45418eb9263931667e492c518b246449a99407249a3f147d88c071bb23094a2c90e71b6e3f147d88c25173a1ab48c98dc1229136de8828bcd1b7636dc96e4c599ce6447499f93fb23a14b7696e9148a6b33f147d888291ace30948eb945926a6439c2c78e6726b2474492d8fc918b24e6c73993fd180e37542f48a830cde473c9e491910d5a2f3488253fda56e10f47e291d726b247449fe8f5b1b02501c78653599cce3f147d888291ace309495b843d1eb6163c9ac8ef71c1a38946818fc9277a4cfc99685e926762f7c5f28bf3180e400c6ce8df1258a3e5c9678c8524594d667338fc51f6220a46b38c25256e10f47ad8f610cc63b0c79b91e521ba501ca2c93530b1e4e6c7398ddb0e524d649de8d0b1f8a3ec46b38c25256e10f47ad8f610cc63b0c79b91e521ba51649a98c03265a2a0c04691491fea36ec6bb84a51ecd342e6858bf30bd2409478686e90cde473c6d98d81249a46441938f6726e231b2685d3590e52376c7e28fb11052309495b843d1eb63d84a0391d726a6342c3748a830cde473c926945b229246441938dbb1b82378c61e8ea71f8a3ec4a2c935321ce36449b8915a9d4f34047f98fc51f62309495b843d1d4e3b44a4c8f29291a520c5cd807d1a963ee46038d129a173f147d888291ace309495b843d1eb63d84a0385e9180e3fcca7b533fa56e10f47ad940728b24d4c87386e90cde464499f8acb22b6342c7e28fb1280e301c1888c349a173604786533f9f8a3ec495b843d1eb6501c99f8c071b023c3299fd1cf064e19bc8c88fc51f6220a495b843d1eb63d843318ec31e6e501c99f9353280e1ba49268a831f8a3ec461292b7087a3d6c6d58b9b1a9637646c08f0ca67f2c848d28c3526e20a2c9394e919f8a3ec495b843d1eb63d843318ec31e6e479486e945926a6300c2528b211ece3a448d250039f8a3ec44148d67184a4adc21e8f5b1ec2198c761940726a644bc8f38b211b0236ac5cd8c070bd21ba48018a82a6b33f149ac81df263945f67be9006a22b2e6c6d5940728b24d4c873915b220a498c88a54119a06321c22f9410a8d7386c33b8fc0a6b3163c9ac8fc89a1f4d94a844eb7998e337c64283671d6d31f66628e1f131e3b248f68c7d22661f2a7e6cfcd2111421e6399086a9d73014a75536b9a1e4daa9b0cc871bd653bc977888326c251aa74ad1e31d0a3a5466ece1925323fc42b192cc9a2743846c34d0f9a1e344c66e937f22fa478c742948d1a1e344c9ad933f07d24b0a9aece1926b94cee6048c25267533768be91e31d0a337468593cd1ab63fac6854d5b9ab62f248be91e31d0a4bdc91b53cd9a16343c68993cd19ba45f49668e2129414f366ad93dd2799342e66e8e2122fa342c6828bed1be244e45f68cdd203e356c7108e8122fa478c74291ab189a10f47ad8d071a0a48dc8cb90a31f32263c3b28f9d272a361a89cd2cd1c4637ac89c81a325312fb666e901f1ab638848be91ab189a10f47ad8f610cc63b0c6878d1326b625646838d0517da526481190e11f3a4dbc626843d2932408c8708cdd203e356c7108e811a1e344c9ad8deb278a3ee46a2933ea6df4b348cb8f991ff2399c95c939920294e5697b9395035e3e5a80fcd0f1a264f747408c4d087a3d6c7b086631d864d6c4ac8c250d1217a45f98bfd203e3fe266ece812356313421e8f5b1a1e344c9ad89590e5e0d547ce8d5b20464f747f5949919ba30243c0936e99bb0d546ad917d23c63a147cb8cc51a1e344c9ee8e8126b6256461286890bd22ff480f4feb9a1e344c9ee93cc9d0345f48f18e85291a46ac6878d1326b60ba4626843d267e26c49bf8e811cae) (ReplayFast.packedGroup 6 0x323c7c6917f204a2f4a962cf9d204653da92dc58f1c9a3f24967925b261e4b147e287c9298e3b3c858935aa59f3f148eb91d1256e10f47ad8f610cc63b0ca0392cf164240945e94c899912322c84a52cfa59e4adc21e8f5b1ec2501c6d58b9b1eee232c78291a51ace3f147d88c25280e4d4c6ec818f1ba645428d2cff329ed3dde2c78e4d1f924c3c9628e1f1eee2fcc8f68c8f001a464c8d24f779eee49345bf8b9b16d6359c7e28fb10d124c3c71e858f1c9a3f247488c2526a6439c18888890b56083426e85dd2312455c8c191412256448408c8e7300c2340c7db85711cb246ec9de9447283546ee95b843d1eb63d84a038ff329ed3dde7bb924d173636ac5b5930f1c7a3a447e28fb1184a501c9a98c0b101a445c8dd85aa9e0b4c3c95b843d1eb63d843318ec3280e3c1481295109e0b4adc21e8f5b1ec2198c7619407204a2f4a967c58f1c9a3f249878bf3234a4ef496751a59f8a3ec4603930f256e10f47ad8d81234a3ca478251938b1e39347e4930f1c3e4ef47e04f77a56e10f47ad8f610cc63b0ca0390251e0d49365be8b9b1b562dac6b38fc51f621a242c78e4d1f924c3c70f8e3d1d223094a03935321ce49347bb8c1d2326359c7e28fb10d12163c7268fc9261e4b1470f92b7087a3d6c7b0940728b24d4c8738dd91816376c7398d032736441c2c78ddb1ce64e6ca038d031b6a36c46ec8b7f17362dac6b38fc51f621a247268fc9261e4b1470f8e3d1d22309495b843d1eb63d848dd91bd237e47048e191c5238e194424251c7a38e16ac9028f3b0b1e376c739939b1a06302c6ec8d671f8a3ec43448e4d1f924c3c9628e1f1d223094a2c935321ce462c5dd94fd29ca2f4490c8bd90b1e376c739939b280e340c6ec8d671f8a3ec43448e4d1f924c3c9628e1f256e10f47ad8f61239e0c9c9ab93bd28452f6608c8c5717b204941939157239a3edc2b88e5920aa4ef466194471fb9415695b843d1eb63d84a038ff329ed3cee33780a50232018462f8c5718ba486479d905520e214b485a8d9f1eea2e8c9ab93bd2845441e44f910726ae4ef47f994f6a327464c88b94f90cde02942e2868d0fae0acc89591212376046461a85ab00c2315c62e8d4d24324154838911517b214b485a81fd1b8a194415e90b89b8b2e946e24bd98dbe359c7268e9120d62f647d354239fe653da926cdab1ace3f147d88689184a501c9a985e90dd22a0c046924d28464c72987cfc51f62309495b843d1eb63d843318ec31e6e479486e91d7280e51649a9930f17b6300c9cb8ff5256e10f47ad8f610cc63b0ca03921b261e163c90e8c470b1e39347e4925b1a06138ca2387ef0b42389c9198f5d1b26343484d4c479ce6311c7e28fb11806376c8c98c25272e2dfc91f931ca43b163c7268fc924b64c3c95b843d1eb63d843318ec31e6e51649a990e7243a36f46058ddb1ce6340c27194470fde3bdc5dd8bbf261a38841aa94a121260d9c5f74ef79f8a3ec49cb8c03184a19bc2f48b51247e3dda90ecfc51f624c3c9cb8c03184a464c33785e911162d444ce84b30b1e39347e4925b1f8a3ec49879397184a501c7bb8f8d243a48fc77b8dc91a06138c9198f5d2019486e590902517a53fd68e886891ace17a43748a83011a19bc9268ff5243636d46bb8f6728464c7290dcfc51f624adc21e8f5b1ec2198c76194071806464c590902517a52f6607d8d9f17b1426e71083551f32424c7f8909b15461e34656921a9bbb267462f921ca61f4adc21e8f5b1ec2198c76194071ff144ae7e28fb1184a1ca48958de31eed4ffe17d89df0bc64ffc80254c78b1e39347e4925b26e539367e28fb1256e10f47ad8f610cc63b0ca038e4d18063fe472692b7087a3d6c7b086631d86501ca6390251e09531e95b843d1eb63d843318ec3280e40945e94e4d9f8a3ec47268c25256e10f47ad8f610cc63b0ca0394c715063ddc9878b21204a2f4aa63d4c71bba36d46de92dd1b363f147d88e4d184a17a44458b5118ae3ddca09907ea98f366c7e28fb11c9a309433785e916a2531c7bb4ddda80e4adc21e8f5b1ec2198c7619193164240945e952dd8b1e4e6c73992dd1bba4adc21e8f5b1ec2198c76194071bb6464c590902517a5377696e858f273639cc6ee8d9b1f8a3ec47268c250cde44ac10b85e8a3272e6c6d58fc51f623094a03935324b2464a96ed2dd23924adc21e8f5b1ec2198c7619407204a3c1296ed2b7087a3d6c7b086631d86501c8128bd29e0b3f147d88c0718124adc21e8f5b1ec2501ca888ff329ed54469b591e31d0a3e5c74892b7087a3d6ca0394f72a223c128e4c58f273639cc8e492b7087a3d6c7b086631d86501c7fc51c99bba376c6cd8fc51f62393461292b7087a3d6c7b086631d863cdc8f290dd280e51649a98bdb1806375c8e48fc51f62300c5ed8ddb184a501c9a989dd25ba05c28e4cd771f8e3d9c5cd8b7d222e47246e2907f06122e926cdcfc51f62163c6cd4e919f8a3ec42c78e911f7a3f246cdc6930f1e366a7ded2b7087a3d6c7b086631d86501c8128fbd1c364adc21e8f5b1ec2198c7618f3723ca4374a2c93531b663d9c39391e31d0a3ef47e291d71d22359c8e893591f2e321466383671716337a7decfc51d223ec47de92b7087a3d6ca038d811e19359e7e28fb10b1e165c2018d9ba73639ca748d2b7087a3d6ca038e911b36))) (q (q (ReplayFast.packedGroup 6 0x408c71a8f97190a53546c38f95259e53546c3902323062fdc6e89519277648349e79497259e4daca6a8d871ba2460c5fb90232a324eec9068e67279e544c6f594db1c6a3e5c7908cbb16f2321494e8367110653649158e011c263e2c78791891f62510c0138e7ca92f53448e88f551ca6525c9704f9597f252646628f950f8200549288d931d5e39bc48c81b318ea3c3c6fd8dcb1af251fa970c22322415466967936b2a322de4a6d8e351f2e14045df918329aa361c6429023253a4b8495b936b2a322de42b194db1c6a3e5c2808bbf230653546c38c852046411c60c931d1da23ca4783932b29a20d9c86187c1002a364c6ac835518b62c7ca1552e19e1e54b4994918916fe12947aa8fb1171e474421e83671da2430c79480151e0e364c5e38d591cae0d546c592e09bef4dac94488971f61411e967936b1c262de42b194db1c6a3e5c280918317ee53546c38dd1190a408c82390c30cda0d9ca3f80731bee24240d183931b262ddc8d88cf9232642ac6fc8e41163e48348bc91009bef4dac5bc94db1c6a3e5c28085631c2653146fb90eb26d63d5c8d08073296a467a875cded244a3564642904721861df4a3890eb259e24c4a6d8e351f2e2de4642850121860d9c3be94711c26158ca6a8d871ba2460c5fb9193057241245bb81d103d233cc67c848b20e641dc733920d1c8243cc69291f6a1d744ec24a8b3721d64884856547fa6d64b3c7c692b1251251fc9085193a6d64b3c709918317ee53546c38dd129b638d47cb90ad1a862a9c4548e4118b648348eb9192a08f4dac70987c1002a41247438d9300e653148cf8df729693c869b58b7929b638d47cb8c8520463e543e080152092364c7908563208e329c6fd928325f63a1c934936b256e4b3c748951929aa361c7ca8f21177e408c8c187c129b638d47cb8c8516f2411c00a8d930ac637ec7688f291e0e4cac65392fb188a4a0c94e93012312399c77c8f55221e30f2934cf0f1c262c7c03992689e4300546c98b5f23062fdca6a8d871ba22de4a6d8e351f2e3214811929d2a264eec6f593cf248253144418f0f23a246247aa4f9596f2536c71a8f97190a35c485e866d13fe140463795131c4637ac920922703464f846fe8d52a9ab2de4a6d8e351f2e32146638e1928de544c6f594d51f2951be9b58cc7190a1404823946f217a242c3e08ca725f53f0e9b58cc7190a385c7e1891918e242f43e092831d0d38d68118e35293237c47908c871c462de46f5912b259e2de48118e3529323c846f58c87177a288c0d78e031c3a37ac7fd9141198638746f58c871922220c8f59241208223648fe51419eaa4742701cd871da23ca478394eb1e1e53140d192411106380a895d12b1b0e330c8a092432482013489b51419c3a4502895d4071922460ca8c902317363cc47d98ed11e5145060d187cb1aa631d46714e359c6a536c5e44f21aa32408c79093ab1da23ca26bcd36b06ce37c46628e1d1af23cb43e08b5f123244dc6808e86a307408ca7b51579f1e2d7a96bd2b71bb2301c96b4e039eaa4742a3fcbf9279e0a2ca3f5189a59e4c0411189212311489670092249bf737ec7015121a6d644848eb51899d2252e428c8c172239439e8ae879320f14f3e96793ce9ceb39d498e547f932a51fa905d2cf2416483c6ea924d23a20ea42fa928aaa332c84a8c4b6ba3a249369b58f4f23ad464e1b391d1273a3ec26e9cfc51fc234f46f0928aa87b2ebc5da9270a03b40947835365a6d64adc6148e6726ca0c6c5c78f190d1240746f1943ca2a34adca8692c31a7154de95b8b931596368ca9b5353a59e15b461b4d67a6d64c3c5cd8b8f25420fa497c51a593625422957d0631f453e9e92d8deb177a3c1c94f8d4f08be321c6488bd318863ff473c91e31d0a38645c392411f2e068c46c87b92532395ca628fa71cce15e478c888920d53e9e8fe91f8a913496ca4494f7204643845c391e31d0a3e5c5de8f071c3237ac64392991aa62adc7d387b928ee4b6c9208d0f1cb2220c21e8f1f1f1e3ee44448a23255d3e9e92d8e1929124a646f58d53156e2f4ca6294f7204643845c391e31d0a3e5c5de8f07190e32447e08e7b1cce47f446c92db2482343c72c88831e3e3e3c2708fa69a9f353ca845489a4b6501c7e2936b29ee408c8708b8723c63a147cb8bd316422e6c5de8f071c3237ac64381a3072651dc96d92411d46343c72c88831f8210f47c78fb929124e0c81e4b8797a638646f58c87192253546638f959f2a39ec5b994e9217a4bc63368c6f25e12dce3e0801522c6364ca6291fc9b17369c6c553c79c521e549e35121a07e302e9828e789e47302c7914dbda56e30a43448c131b5a513c6de8de322414c0e8598ec31e6e4c0a890d2b7298e1a2488985e924b2165c8904e4da56e531c7268141206637240ef8d8916e61a246148be7173617a47b38e6719e2395c5c34f05992a324c8994c13a61e304a87ed0b31d86409494f4e75aa62050473a4f7786aa4dac3e490511eee0a5487e4f77a6d61f24828937321f93b6e95b8c210f7a3b6a858ce27052a41d29adc3d7256d531e4ac92b6a4b7299c95b4fc585d24ada987c4c7256d393607a92b6a59f2bc495b52c591ce4ada748c175256d501e3fb92b7a56e501c21e8f5b1d224b14967858f1c9a3f2498792b7087a3d6c7b086631d86501c7e2853324b6) (ReplayFast.packedGroup 6 0x54747878f971d0a3ea45c78b7721664d7c736951d193650ac78d8829184a3cf481f8f0f1992158c940800d0f722d546c992251aa6381c923930528fe5422923cc251e7a40fc6a78e79248e408c2148bf327c14a067e091f917e6242c8118e789f532fbc7d490571f822fcc811912128fe542282bcdeb190e1ee45aa92db2482364c60d8e5911064a6478c8e570806415a64dd1e521ba2dbc39393d9a7b2326c64c92809cdb54745908e6d23ca509c86e8df9171e2ddc4148c2521663c3c6049023224251fca844df9a4ca4f665f78c9519264a02736cb7721664d7c5c74f5998324c929afcf0f1f0a30944148bb7a05e5424a3f9120a4df49bc9358d771e8554c62bc846b2a612ee66fa94c096ef2e3ca8e8f8324de2ddc7c18b21175e2ed48ed8bb9176e4d7c3179264a6bf3aac64a8c931ade4d7c7e94b778c5e3e5aa8ecb8f2a3a2ddc6078c0d1eb254745bb943d1e6e3b0c3318f61171e39b48c993d89eb33c647ac8df9001a411c5908e4da612398c7554f599eb23fb25bbcb77171d54765c7904716ee39b48c9951d1642524c5bb949b2596331c70d93d91e323f044148c2516aa3d74a848f5103be39346094cf19c561f7467850eb97fa396ca899101880644828bcc58b273a544a7acc58b1eb137e68c98e1b198e3f028c9c6f10cee54c2736cfed289654227acc6ef273a41b29ecce1b1e1e337c5aa8f7d1eba4f643dc8d031eb239b4a8453d9a1fe54247a890331a8a18346e48fa30fba3e62736cd451f452dde78d942b16ee386c7368f0f28fe5422736cc1b1c4e39b45bb8c1b1c4e42cc8908e1b28563c6c4148cc71e1e165c9ec8c5d20023f043dc8b55288e3d748c94e6d9e32138c7368cdea32739646788e5720d92dde7f6944b2a1150ae79e937d264a336ca865047971e3e0c78d8f3d198e3c3c8238f830b7a4542823cfed26fa4d7400687b91d1654248198de31836365ca23547f9bc640ca6cbcc851b2d39be6328c631c323fb49be935d29ae1ee4a379134a5c34a7c5e991e31e7a3a1470c92e11fda4df47378f9729ae51bc9664e6f97a61c9c59052e1a8965422a21d151171d3c3e0a095089f17404c3314fe19b4e3f82700c6631d863cda7f0c4a91fc148ae64787c91dfe42c487f90511ea14a7694f8f071e7a4a247a64d679ace2e3a65dca2317f63764944856d24f6483c30a904e9acf3c645908b930f02359c2cb8403224242cc6128c1307d25422785cc2518260fa4a844d67aa123c643c08b2117f6308472d9513183a359c85992bb2241404633b901128d54aee39492ba9fcf0cf4a8351719dfa51ac8b8514f87d2513a894c88926693a3e0de8e8e9e4737647f98f229a6b2d44a894de9964201a469a8de898d33fb462d8027260941ae7a893730c1a343a9b5c2231242448299dd2711f2d4b3e97f93011b0953ae96794eaa98f531c99d5215a59e485262dd36b18b5496e92d906aa0af496c82b4c37a59e30da7e2d0e11f8a31a27b9cfc51ee52f369678bcca4c3531c6f18c2507d249848a791289d23531c8a74f31a80e3cc29e9d2cf27a553f6a0394fc98773f1461d53d9a98e4f62911d4c724454c0696793009e3f3c7c8704b8fa6d62e3a69dcfc51a7540a69679028a83f507c95b5445a59e511261ad2cf18694b9e92d92e69e9b4b3c7a6532ba6564ada93dd27b256d50bea1792b6a7274e4c95b52779f8a49daa8acfc52a294e0e7e29382a89f513c95b4c4998924ada6a2cd45256d512ea2592b6a5874b0c95b5279a98e49e2a40d481256d50767e2941ca07b4dac81e5033a0664adaa5cce91297152ae96794aa9beb4dac6fa5399a98e4e62996d4c7265953767e294dca6534b3c9944fdba6d63f6aa76d2cf29d9439696790e4a5134dac944544da59e3f9ca264e5ba98e396aa0bd36b282d4df69b5937ca8174daca054f9f9f3e4ada979cfc525e55036a63940ca6ef4b3c9bb5335a80e4cd29f7d3ef256d4e2e9c592b6a7ab4f5495b52fba6d64bea5eecbdd02da0bb47854e7da6d639f29add2bd256d4c3e91d92b6a5834b0495b52bba5764ada884d109256d3f7e7ef90e09f3b3ee48704e6ba59e39aa7c3d2cf1f0d34669b58d18a1ff4dac87f5171a6d645c289ed36b227943e69b590f89d0f4dac743513ba6d644ea8d7d36b235d339e9b58ce6a223444495b5015a02a43828c1cf9d230540fe9b5903ea5434c3c95052a3a4b64a8a88cd119256d448e89192b6a227444c95b4f4fa6d63d3a778d4c71de140bea63902e9f8f3a447e34f83a61e3e0a7f0cfc51fc135de7488d769d774b3c75d4d15a6d63f9c68a81a6a4234b3c908520fa59e483a854d35b21514836967920ca0ff4d6c83f4d3d9f8a34f2838d25b20e141be92d906ea0db496c83650699f8a41a2790d4c70231544ea6385e89dcf531c7735497a98e222a827d407209d4b1696283a6a7434dac7f393a11219319ea6381191116393c72f8c6721255246a1e94909ea33d44a8453bba98e2ff421c89211115546648487c92106382c6784f9596fe2e6c6094d87a56e1cbc0ae901329023e8aa6ac5192a114ace9b592b71cca316c9828027256538d67ad8d3f087a182c78c50e3a486438a97ad2b72306474478c94d1249a10f4a2592f4a047531c2f48c5109d940b63ca902ca9b73fcca4c4b79a6d61a5c3ca8ce6a6db501c9b650e1a1c2460e8c18b7929b6)) (q (ReplayFast.packedGroup 6 0x46d47434be98aa2331479a8be904124a0c48c8ce69e8b33146438e1d1bd63d1463a8c7124f949fe6f88bd31642478c7428c91275654dc7cb8cc50a02321493f90bd0f82329c97d4d8baa3a362c6009183259a321c5e98b211e3210f45bf8e1d1bd62df48318f9d22ae1f2c647924125b6242472c92991cae1cbc6e951579f424ac26e9d4dd188a374a600d1e31d0a30047cb8bd30e4e2c82600d2cd18022f4a6c5cdf123c63a145e98d8b198a140493f91569b17478c7428f9717a62c8464893ab1c3a35328f3cbd3164232449d58e1d1a99455e64290bd194e455a5cccbd31c3a53ac7758755036642544848c8f23e2397c7aa936b298d30067a2891925615476a8e8c011732479c5e9951d173230045908b7f094a460c4e5872f1cae2f4c5908d8b18923fb4926843d23a254547ce4d8b93961cbc72b8c9127562f4c59094d11596542498e843d1b15479e8f38d8117a62c845bf8e5719224eac6d1932b1e3210f46ac8f9d10a234f46f394d09ab3272c0ae92f4aa67395c39789cb1b15491e344939d184a544a5cccbd31642478c7428b992306491c5cc918317a62c847b086631d8654cc6428bd32a3a14045cc918318022c8464893ab094a479c6ac8d7d1b0224245f9932b1d163c648e890c3284e10f47aa8e4f202a53443f0940caa6712947fc52478e4e3e5a5cccbd32a3a2e646cac5011ab23654a384b999ec2478c7428f9717323fcc5e494989b17362c7ce4c0197a62c84a8e8f6118023fcca4c84a52306491c8f18e851af624240d18e8b2a662f22600d51d19224eac9238bd31642368c8f18e85253e300464893ab248e478c7428bd3164232048f18e8517a62c843938f9706aa140464291dc9903460c640853317a61404a3880151b263562640cf971c423532600cb991f2e14046428c01230616f42b190c3002a364c7f88e57049e32044288f9d087a42cc7f691511ea932062de8c811f3a362c69e8de72639320621e8fed28965422600cbd30a0251c400a8d931af52e665e98b212a3a32449d58da3173230042318c812212085c8275247a3c63a145e98b2113be0d9c8c187271f2d50767d88f4f1892507461e551da3c63a14a8e8f61248e3ecc8f18e852a3a3e5c6008fa902924db45e98b210e4e460c5bf8c37172638e49668f61253e53b47988dbb1b8e36e4a6d8e4f042e53bc71b8fc512123e6ca3452479fe62f24a4c4fa9aa3a3d843318ec31f523fe261bd1e31d0a54747cb8bd3164230dc8f18e851f6654747cb8c011f52479c7b086631b0253ac7758e13259a491c8f18e852a3a3e5c9668fb317a6319434b8f2f2562358c44491e71b0230146fb911126d9491ea77924723a233049264c378e4e460a7d4d1e31d0a2f22600cc0518023ea2660d4db23c63a147cb8cc109d230dc7c380272241491e8f18e852a3a3e5c7d98bd318ca358c44491e71b0230149058bd526d944465ea920e9c6f3ecc8f18e852a3a3e5c0a48bd3259a37ac63294ef1aa64a646b38e3715fa1cbc78f924d23a2358c44484e123ce44444ca8d8099833fcc5e494989be737cc6808cc0aa3b54749668bd3190637ac590929f248e37f47108c6f17a64b349238e21190637ac5908c9b087a53a496d8f73248153a6a8e92471c422f4c9668dfd193610f46418deb16be53a45f99427202a421c7aa8fb11e9e512c5db4c6fa30615448318c6f087a3fb45c790a517fa2dac4ce93671cbe4d82852d0a51fbe509c5af92db2482306c72c941e98df418c6418b211f3a00446378551190637ac92192db24824a3c44184eb070a2fcc82e8b6b202a04fc19594270f82005475291691f9e431c8628d7519de34b49044c6f96be068ca388ea1284e31bc5f9901525de3fc45b58e571eaa3ec48e8852d1b15429600892c32a112dae4ce936727320eb49ce8b6aa84f1df419590c299374c9460c9508976f30f4a0eccdb23a5421e117936727320eb40a08f4f263953a66418e2329d2365c4ff93e1244d491ea8e92cd248e4b345e98deb210e4b346418bd3299254746f58f610cc62c8494f85bd283a42cc7aa8c2510523c3c5db541d887a3e746d3941d094a36ec8f38d811b963baca6281a32482396469e8e570be2326aa0ecbd3164254749668fb31b4e12948f38d8117f226545e693cf1936395c1aa941d23a244844908f54a10f460c2a8872f29b2420c1c29086a48f491c8c19427087a4c9460c9508a84f491c5e98b21284e320c6f58d0308be4b6ca6c9451214a068c2d8852f06ce354c82f8afd246238bc83954279ee6509ca6c83670efa417480a939902824e74a68542797a62c847b994d91c9e0d9c3be905d202a30ee5fe93669ee739644418a7d1f3a3dcc6d3924d1ffe30ec8e8524797a637ac590929f0aa2418ca6c8e5908be0e1478d8e571c0e10f47ce8da700223f8469e8de11ffd381e8598fed1836507c7aa5281933a4d9a78dc5512106421e4848e8b1f36421ca384c9ba94247447aa948129a154765e98f610cc63b0c590951d230612947fc4fa99b02479aa8ed2cd1f66198c76194f71ff23fcc6e88bff179a399c668942b9bee2dde8e8936b1ea941767aa8fb123a23d3c9f78e7ca0bf417c686905ca9b7375c6ea94da9eb33c64a8a8fa29ea7245c2e3907520ee22547a94d65a9e63592736ce6d1c363d64a844e6d9cda1c9c5c78b7721664d7ca158829184a) (ReplayFast.packedGroup 6 0x362c21e8ff91eb64a929d5d4731c322f4c5908c9123c63a14a378f971a9a4eac6f58f071732538474a8d531cae2bf4511907109c22e3c78f52a5a54a3b0a838d4731c322f4c5908c9123c63a14a378f971a9a4eac6438deb1e0e2224838906f1cce39646b554e1a8e638645e98b211922478c742946f1f2e35349d58c871bd62e6494f81a307263a8c7e094e1207a4b6ca3b92411a9e396421e8f9d1b4e37844c48b7f1a7951bea398bd328de39ec5e99473198e38646f58c83217a4bc46b8546fa8de4b3273dcbd328e6331c70c82091d46538473d8fb3259a37ac5b94fb3a8e651bc5e94c91973232447d98f5523a13ece5e994731c323ecca6b946f259932465cc8c91171e10f2648cf5b23c63a147cb8bd31642324439391829fc300447f04c91a3c63a147cb8c91259a51cc70c8b9929de3d548e84c9197a62c84a398e19192235349d54fb3973251cc5d4d40b1f612e665cc843d1eb62f4c59091e31d0a2ea47cb8fb30e4e460ca398b7f1c3253bca448d8b23a230248f18e8517523e5ca448d8b17a62c847d98b99087a3d6c393918316fe51cc70c94ef1bd6321c96d92411cb20e143368cdd12120e4c7cd8f8f23a231148eb8e6f2a662de48444cdd9f66478c7428ba91f2e2f4c5908b7f1bd6321c9208e5925b652246c58b99087a3d6c393918320c63e74a398e1929de2df466e90bf25c25372604c1a3217e3bf466d9000a9133ecc8f18e8517523e5c5e98b2128e638646328d63173210f47ad872723063d843318ec31ff2330ca448fdb001a53827d9d1e31d0a2ea47cb8bd3164251cc9d58e191a992e1e9268fff0af247425d4d47317522e1c9d54efda3a23c44961924ca8d7386c784946b1dfa3e3a5d4d47317a62ea4a378fb2972715e4235913ca5c33114737d1d1249a507c8904b99a8e62f4c94f8f3d173239bc8d28b212a3a54225ccd47323c638645cc92e1253e42cc7428bd3164236ac5b68c651f2e2e4c6048b7f16fa358c6a68f072756415c6618c25035e4cd47d38ff92636510476192590cc617147b0901324ee4aba82bd47323c638645e98b211d0a3e5c6a693ab1e0e4a7c0d7905729c23e9a5cccbd316422dfc8f18e8517323e5ca398e1917a62c8494f90b31a9a3c1c9d588891e3252841aa915124992e6694f8f3d28e62f4c5908e6f234a5474a8451018b2e4402a39d473253e2e647ad843d21664db480993fb1e325424a9b8d6729323d5461486890a3243aaa4cd49917a62c84995929ca9333fcc93f94989acf54dc5e98b2117323d6c21e950907d24fec78c8b9b253e42cc5b6927f1ace36f47aa4d67a8e64db480986631d863fe293fcbd324fe3d149664dbd8a32300c6de553797323d6c21e929f21664fec78c947326da404c5e991e31d0a3e5ca9b8d671e0e4b047f994f69cb730943448e5aa7f74a7c5cc8f5b087a42cc5e98b2127f6430c710924d2a3a5422861d3fb17323d6c21e929f1e7a42cc8f18e8521863e5c99c8bd316424004a8483e9289e35146ef8de31f46493460d8cf11a063b929fdcb991eb610f494f90b31eaa397c5cc8f5b087a4a7c85994d5234a49348008e2106aa2e647ad843d2456478c74290c31f2e4a7c79e90b3267251cc9b6901317a64fec5c1949926d63fca9fdce211eb610f494f93fb18864e4c6a78fa30c1a37b42f18e2b0fba3e642e391b71d3252944ec909f048a4c4a9fdd29f27f6306a99cce67282e49347aa91a5298d430e94f8b991eb610f48598f552a122f4c590929f21663cf488683e9258649347108355282e5464745836717a6430c2809338a6db2e647ad843d23c63a149b68f972a122f4c94f8f5b087a42cc60c8c29264a38847aa882929023c3c7d1947f02ba3214890902317e635f4a6492cca6db2f4c3938b20a8e72e648f18e8528e64db47cb51e791063daa9b6cbd31eb610f47a8833d2a124a7c859936d249a1a5c39791e71eb610f4a84929f21663d449b6924d1e7a505c80651e7aa6e4eaca8384b11e9242fa806c72f1c421a5c5e9833d2a0e3e6ca8c4d19a36e41448068d18a6db2f4c59083e9253e3d6c21e90b325863d5265cc6970e5e4212a39cb991eb610f4a399508a9b330a46f1872922453d667ad843d1cae14cc31c8f58a8e751cc5e9929f1eb610f48598b2107d237ac2a88f5525864934710872f29b20e1478d547397a64b3428094711b2a00544668d9328e542fe6f58e210e5e420a861d0c3197242faa39cbd31eb610f478c92cd253e42cc59085631fe2272c3978fa327064932a9bcf192a6e2c82786cd671f2d54766ef914e97332e64a8e91e31d0a2f4c786951d17a6478c7428b2128e63e5c9b691e31d0a5474a398f971c3a53bc8f392cca6db1c9c8c14f0da3a249fc7d992cd1e8a3e5c6c588891e1a3604602936d17aa37dc9074b99aa3a478c7428bd316422e6470e94731f2e3cb4a778d4d27553cb65e98b2123c63a14a398f970e4e460aa39cbd31c3a0d9c6628c8528e63cb43e0801518ea49446c98dfb1af1362e5e98b21173654dc51191291e0d2e665cc8d8aa583222460292c126da44845ea83a9241d2e66a8e927f259a3ecc5e98b2117363d8433191e31d0a2e64a8e927f259a3d145e94b999f2e222451193351e1a36049608deb1732448472b83a924b52fa62a88cc51be22fa46398c7123e61f2c1ea8eff248612c489b8d010eba)))) (q (q (q (ReplayFast.packedGroup 6 0x4c5c5c78e67285e37829b2cc0d052a0c6c6874be7981a4df48c98f3c9a37303470f8df11c4a340c68d8c7f1da644caa17d29f171e303460f942f17ce2ff460393650cee4bfc812542fa53e307c5c785191cbe399ca6c8689184a3034790942f173e4a7ca178e67171e1a246128f21183e53646068b9b2a624d94859867722424bfc21c9024973f2e7c79e90b326fa448497f8439204950be7338b8f0d1230947908c1f0a32397ca6c8dad1bb250bc75d8b9b2a624b5c8599121087230d492a918e9d77399c5c78689184a3c845cf90b3224210e462f8c351d760a2c7c292ec973f2c845c786891ea23034733949b24d64b9c9508f431cae2e7c5cb8e1f21062ecc79b8ec30cc6404c6068e1f1ea22e3c7338d1f28a249b44d7858719722f4c2588cc51dea3aaa936cd3f27323e12841cd0f0c1a420c6478e4d24d9420e48487c92106382c8514f8b9da23ca25d8cb6f1eb610f45d98f8b17612dbe5d88f610cc52ec65d88ec31e6d2ec65d88b6f17564bb28edd0b123b5478685891e0975b2eb433192851eb610f45d99012975b2eb47618f36a50b4a146c44bad96da2eb2a98cb9b181a2e3c1f492a126ca1a2414a8f18981b2e3c7f691a5181a54c4a4d951d2a1154c694f90b3181a3d843318ec31fda54c48124c0da53e2e3c7f691a51cce30348598c0f181a42cca988fec981f303c78d929f176640748098b8f184a42cc79e8f5b234a399ca21940b2a1a22345a88f191a72507c77395131bbe4484730806118ba2fcc6018c571a7e41b483f89af0f0e371c6e78f7120d2361423e90d90b1a3a3c8c091f2a0d3409494f4f1ba5fe409280ed29f0cc63b0c8124c0f984a301c9e98f9f292e085c62f941f224154c65c791a51cce309491191211d22507a606cb8f1fda303478c9531234a303c79b92ff18223e7a607cfed181e49aa608cb5125865422607cb8f234a5474a844c0d981a303c5c78fed234a399c5d98c111f4640747f68e67171e46945fe8de0a03b531c3448de11f3e41b45f38c031cae4a8480e8e451d864bfc33190131e362ecc6068e67181e2e3c344906d234a37845f9901d1d86198c8098f5b0f0e3dc472b8e8f18723e3428b8bd29e373d0ca48943d1bda3e5c70c8f1a9bc330943449512a03b2ed45d7901c982330346088de1131241a46dc90a897672ecc5c753f99c624fe25d9d29f1766353c73692ff1e1e309441493172046544c111912121663e0c937926b1ba23d0a6a7cbb31d86198c7b08d4f2a123d4473693251852077c97f8e1f171e3c3c4149481180e408c987947f1f46544c6e491211cce225c8598f191f0649ac67887dd0bc63e142e391b7287e30ec4ec8d0f270e34fa6a7cc192a113aae7558f969f3f3094603811f2a252ece5d98f3724d642cc800929f1a7230a479b8bb324d642cc5c78f0f105251fc890902f20492ece94f8b8f1e1e30947c1882921663d4469c947f224240bc8124bad975a2ecc9765329a652361278bc9211cd5308e1118c23292d51363ee922aa3ff332492e91ad032210a48ff546f9eaa30f267ad1ed19ea47ca878cc6318ca43c2965c53320a142c686e90b1087a3d6ca3950b1975e42c479e8e7d177a4b2ca37944d21ba479479b92ff1d86198c78b8fed1f3e2e3a858d46f289a43748f28f3725fe3b0c33190b1119a39b480950b1a1ba4794a268f3725fe3b0c3318e19216243748f2944d1e6e4bfc5d78bbd259651bc76186631e2e3fb479e903f1a1a39e46a78faca16339b48094d4f97e6330c5c78f431f0a3094349843929aa525a78bcf3d2816386c73690131f5614cc78b8d4f1c4e42c480894bd0b8d3c5e70d8f1716aa3df47ae907520a238a487c544da1ba51347ad843d23ca3cdc7618663175e3cf4a378bbd25962e7473e8d4f0d5a14949af901313be23347318d7b1e92152c84c94171c0d398ea268f5b087a2ebc79e8b9d1cfa51bc86e91e51e6e3b0c331935f202623344ef8bbd2596353c29286ad1cc619345c79099283e505c7f6535fa89a3d6c21e8baf21ba2e3c8f2935f21652e76a268f5b087a2e74a268f5b087a2ebc79e903f1a1a39e45ef946f17c643748f28f371d86198c5de92cb1ac62ef4965946f289a3d6c21e8baf1e7a40fc6868e7909c6340c62190dd23ca3cdc76186631cba4244a268f5b087a2ebc86e91e521664d7c5c75091a02635ec0d193a9288a3e126b1ce63121219345c78d6309c6277c4669091195a3fc25cecb9d1b5a54225ced44d1eb610f45ce92d7171d358e8098f0f1052408aa26d0dd289a3cdc8f2544d9d863d8433154739ec2198c7618f3723c951be86e946f23ca51cc21e8f19175e3cf4944828b159651347c25473a1ba479479b8ec30cc63d6c7b0546fa1ba51bca3992ff1d86198c6b18ec30cc63d847ad843d1e323b0c3318f611eb610f47a88baf21663cf45de92cb1cda404c6488e191eb610f47a88baf1e7a2c8419e8b991fda1cbc7d5937d2a0e3e6ca8c4c919cc632447f6919b2242396c8854d63aa1210f47ad8f60a8df3cdc8f24c919c321cbc9be951897330fa47ad843d25862e3aa39d0dd1f0a4792952d2a51e6d3a1679f8f96a12b322487490f118ee37ac84a553593fe1d74a9a51e3931e3d3c7d84bd3a8fa3f5e7eb9506aa6b54d48f64f299e524a7e94f8bd323c63194742947317323244a378f971ac64eac6618f552166) (ReplayFast.packedGroup 6 0x3e6ca8389af1e1a3cdc7a18f851d86198c7b08d3f175a38d45c794d518752eb694f8dad1e1a2ecc1aa8bad1f023b0c97f866317ce386c8098fab1a361f248db8f9b13b2277c844838521252eb65c78f292a123d445d68b7f1766397480986631d863cdc6d68ed11fe6386c5f3918306aa5354610935b069e3e8ca508d7119e2465c5f74e5d93be3eac5d683551cba39947a8950926ca2dfc5c794d5289e35146e48de321a24ea406f8f9b236e41aa9d4d50721120cf43ae82fb070a3c1498f8fa3250e4ea25d6d5091e5236b47688bb326ca2eb49b283551f56277c5c7930f262237a4003906a975b2eb45d890130cc63fcc7618e1b1e6e479486e8d711ece09246ae506ba0d63b3a987cfab180653546108d771b76371c9878d1b1c8a3f326b8cc85198e0d9ca0c8d709b5b36b45c74e8f89d23a3a6d6d29f1e1a2ecc6d68fab2026198c7618f8117b63cdc8f290dd17622eb472193171cbe37446bb8f6717364b5c8c18b9f204a317ca2493cf1c2a542478c8d451ea23e8c67894e727ed36b6a84929f1c863c3498b8dad26d642cc60990fd173649bc93594d51e8543f694f8f0d1b5a4dac8598c131bee3c647a88e43262e2ecc87e8f371e863e1476194d52972198c940926f1e1636147b090131c9e385469f89af21b543f694f90b31ea23c34a48926b07d24a841fb8d4521fa2e7c5d98f6120263d649ff8fa2a1fb198c87e94490eaa0d5468c83931fe1304e6128dbb1ba23d0c9358b9b07d2453c1fb8c129b5b4a7c7a88bb31e1a36b46e88f811d86198c80990d927323d8469f89af0b0e3d0c6e38b9f21b649ac8598d8729b2346c78c87c9236e3e6c4ec9081070a424a86dcb9f1eb2436c68d5427990a509a6d6d29f1c863c3498b8dd9176648346d689830d1249ec78c8c5f1d86198c7b09013253e14cc4ef8e431e1a4c5c6128f51173e3cf4a6a81d71f02436496788a92042319c3e483851f36401279ecb9f1a8a4ffc7d14c5fa53e3c347c0902529aa2bd47e34dada53e36b46128e431e1a4c5ca898f2129aa307c60e8c5f1e86436495089a721664b5c890808f2245458e7ae80149bbb3094a4b95131bba4832786d29f17663c3480986631d8640948b18f3ca83f3f54878516396422e3c8b1950907d23d4496189191fda387ca0f91f1191e3dda79ecf3d283e31a279ecf291e7a323c5d98f0d2026198c6878ed11fe62e3c7618f37292242cc9b593011dd638448c19163173e31a4a269373285d3cf67948bb31e1a404c3318d0f1da23fcc5c78ec31e6e5244859936b26023bac7088f3d2a1244342c691f09d1f118c9394c699e52343c7688bb31e1a404c7f98fed1baa2fe43318ec31e6e524479e8c6925662f349394f0d971e3c347478fed234a54247cf8b5125853c3694f8f0d1a1e4bfc8124e8f973e458c4ef8e8f1c3e14cc9158d1b1ea21f247cd90849e1b458c4ef8e8f173e3c3470f85332456346c7a887c91f3642168f88cfd21093c367868fed21662e3c748cc25234a488c74891209e1b3fb47868fed1a1e524479b92ff171e4694a8492c316a23e7a786cb21171e4694a8e9508a4573a3c8b18e1f2455458e5c78f1922c63c34687943d25fe3c648b18f0d287a1a2461288972a12301c95d9513183e30d444b8c0724f2398468791631ea22ecc761866320263d8487a8e1f0d122e7ca6c9329273242cc2c688a91a7e4b9c4d78e5722de07a468d4c359f0a4a848599121186a3dbc145856d26754a869508b9b24d550f694f8f191e6e4094a1e94d92165458e687941f21ea2e3a786cf0d24bd43d694f868921e93c3694f8d0f0f963c347948d0f1da22ecc72f8e8f1bea458a786cf0d273a2e3c70f90f4a73b4a7c6878f0d171e30949ce929f173e2e3c7868eaf002a323c3e48d1b1cae322c7948cc51a1e3b445d992a31fe63a848094c8ba16653648128ec30cc654246c38f60a1eb30949ce5163971e404c7f686891f3e3fca9cecfed273a4694a898f9f17fa4bfc8124f0d8d122e3a687cbe71986385c6878c8f001a3f02a1ed491287a3c32a6cce5b29b1343e687941f1c2e330c8f650499992321466f93e100195366880912129b254227fed31f0f723f0295dcde325753b4e7828c7f1da644d2a0fca311ea1343e94f8d0f188634347f695091bbe2ecc6148b8f234a453c590941f1d1e404c3318ec31e6e4094a4892231cf23ff2a0fd5091fda377c5c791a5229e2c849618e451a8a343c6818d0d1ea2385c6618be7199237c45d9941f0f960f546478eff1d5e490c63f931f226641248b1800d096243d46458c8d1da648040c88e2f23fa3e8c2c690ad230633e46ba541f9ea2385c6618cf49a1f2e3ca848c291a1e3d447f68ddf176646949618d45229e39144468b511642507c60d949129363cdc7c28fa31d862ff494086632a2634fc809939d0b0e26bc7478f190bc626f421990cf1fca4202915c5332455346e7a88ecf20ea18347138d0e9d23507c3c78e90a09f188c8274c0d85164f52994d32925fd50be7d1942f18352fce44b9278a85f088c9c94b9faa124a7c5f38b8f26ca3c645cf8b8f1cce3094344942f2a262fcc7a88c0d1462387c8f78b8f1cce3094344942f2a26301c5f994d9181a1f2c68d929f171e399c6128689285e544c5fe8c07181a54c479e937d25fe409268dcb21263e3c1468d8c1b2632464c73b9302973f)) (q (ReplayFast.packedGroup 6 0x32d68f08bb3289232d48f0944923f22ecca24872f25762f4c72f8f610cc63bd479f8bc8a3f33cd48c14cb5998e3cd465a91829deb386c77a931f000e068c3dc907523f232ac9124bd39c363f9aa92c6d72a493f9e71e8f610cc64a7c7f38f3f17913f9e98f86830f7247e295dcf610cc63b0c8124e5b93823d9a79ac4a50a523d9a65ace1b26ba1cbc0068b551b2632d2a24cf610cc6512476190251e6a40f45c38e5b25164aec8d24f3598863cd472f8cc328fa323c00693ec9e6b47847b0866328923b0c79b8bb31886330c6f88cc91e6a385c6618ffd23c23d3c6f88cc91fce460c8d28d451f1a3e740de8cf513961f2c6478fd517a654d463f890921293cd69ec8c851e6a460c8d28d45206651fc7ce8dc91ffe340c37193e1245d47d66428df10aa233d43e583d51dfe3abc87191f49e6b321470b8cc31ffa3d3c2a891a51a8a3e347ce81bd19ea0bec1ea8eff1d5e47d68af84b1002a35d48fa8f349d132ff49235449a3c22ecc6218cc319923d843318e1b289240f476186f10eca4df433b8f37204a3a249528ef521fd3a269ec8f631cbe3a249bf8c9918f93a268c181412639512670d8cc31ec2198c7fe8f3f2892397c9528e891f2d5126a248c3b1d1228c4767935c987747847b086631c36330c7fe8f3f1f2e30ec70d8cc31ffa3c2261dcfe7230551268f08f610cc6386c6618ffd1e7e37c4a24898f1672460c61e8fe71eaa30ec7cb5449a3c23d843318e1b19863ff479f94491c36330c7fe8f08a893460c7f38e891f2d3d8e5fe8e671bc2475a952d1e119863f9c78491829eb7263c9bf4e89a4be3a249ae54739eb651ca96ccf5b254a4b629eccb6f27b13ca67948f5b1ec54a7ea24929e9daf3d6c76b5117a50a445a6cecf5b1b3936067ad8d811e5152aea55929ea4c74a149315259a50a4962924d28524913e766d68f9c9fa72dbc7e94f619eb63d82881cb6f250a440a7c0cf81253d4a1e7ad9286a02b36b480a51839eb6460a7b3d28516de3d9a775ceeb1e51495e5b79256a4732dbc91c5025a04a4a7a882d28516de441261dcf5b1ec2198c761929f1b5a20a4612902517fa30ec8179513202a4c7460b877d207e447473c840329a2337c82489bd1d4601344ec90c89fcf2dbc942862f0e4e3d9a9bfcdf10aa23b248f687cb07aa3bfc871902d22be12c46ba913b23eb26bc8fa4c439eb64a7c7b086631d863e025c3d24d170e4744621846b26fd475e8eb91d09d9f30647ab546fa00230f27abd1af00193c264c78df11c363324a3e872f0f96323c7ea8bd31212003484a8f0918fe340c7ab8d011c3a44ec0de95349eaf1f2ca3e81bd131e4ac47c68e7d27de3d3a5d9cbb31eae3fb4a378f5b1642397c7678c19094a14648c1872f1fce386c7f44fe7a3a60d6c7f34ecf9eb6386c59084a523063b3c70d902d0e5e3fa2767c35b0b8e1cbc83a8e2927420cf4a83546f9e9e469428c8fb0987f3d6c6428cc719923a2c92e8c3f235a460c246871328dd32e67ad929f1ec2198c65c4fe9a2763fa43e490751d9e389c306913c9fd340b489d833d1f36541a7f6d03d0a323fb2964ce2b259139d683a8ecf1c4e38a489e860d235d3fb68d2937d26393d5e7ad929f1ec2198c7ab8dad1eb62ecc72f8cc91fda37c46618e1723de1f2c6478eff171e12c4733903d273240548718d7f230605048d28b930de24df433b8e7529a13d5e76190249aff04fc2c38d74a1c71d748714bb39eb64a7c7b08663176635fc7ab8ec3204935fe7ad929f1ec2198c65c8f5b17663d843318d7f1b5a3d6c5d98bf716423d0c733903d1bc24e64612932d202a525c8c1843928163fa493086f10cee34526bfcf3f17913d5e7ad8b211ec2198c25291831eae3d6c6d68b2117ee12948c18cc71c122d7c1048ea31afe399c81e8de1273251ac7f490149aff4a7c71e8d7f0d0651227abd0ed1d1630fa65ccec320493d0e7ad929f164238f47b08663094a38648c194490d0647e43418f431b5a00347cd87b917ee4a0480a8587027e3fa48168cb9235d3d0e7a1841d16aa3d5c3dc800d205a42cc8d74f439e9e3ec27f4cdad027e49348d292471a8a47447f48f9ca16722a403990aaa243300c61291129f874b647cb51a59e9e4c725d9ccc917663f0c8d24bb3a53e3d6c6d68b211ec2198c7f68bb31cce40f476194c7184a3cdc8128bef27322ff480a95131bc2525c4148439230604fca058d4524c23e748908fe923a12ece70b8cc327da00343dc8c8f298237d47a78cf51f19469694f8f5b1ec2198c7618f80a8174c74a0594d0971f00349f654839be2340459c948323de3c3687187ca9fdb3d6c94f8f610cc63b0c7c04b6f9eb62dba942d2851eb73d6c6d6c43d1b5a3fb47868b8f234a2ecc85994911e86375c601926f2a3a5422859d29f1b5a3fb45c78f0d21663a4478c90d9171e30946d68fed234a300c6089512a5ff375c0e48fc697672c846d68fed171e4694a8e95089e3336b47f6878f0d2644825d6c6e3245d36b66d68bad1e322ecc97f8b8f253e3c347c08c0329aa3cdc3448de1220242cc9358b7f25412ecea848bb31f56404c3318ec3175a3c645c7929f1852409479b94d90d1242cc7ca926a9f571cbc7d58e1b17ce2eb478c8d1b0f92171c7cd8f512a12541c19e8f8529222e3c95d8c1b1a06389ca2394f30cda42227c2cfab17ce386c68d8f510f92) (ReplayFast.packedGroup 6 0x42ce3aa8e150e5e54947f881a3072646c4859913aa65b2ffc6e8920d16422e6c5ed932d184a4b5c9cc9183134e4054a4b9279069e394c95c8beea3273c5c8c953d9a89236029d7d449275e4f646218c051ec23e2c7f98e671d1e3d847c58ff32576387c6628e6717f23abca3e8cf52522474a747cf4f1faa4aea602d1e11ec251249ec8f8b1fe64ebc7338fbf1ec2198c7618f372576301474792111b8e4ddc8279273042e4e2a7eacf610cc633149808eeb1c223abc67a8f8c9d5f323c7578fd51212005463d53d9a75e4f64a248f831b023d843318ec31e9e31946318e67204a2fe49808eeb03661d545c187cb07aa44d48b58fb09a4f348469390aa970738748f88e5f28ae3ec48c18c251052544a7c1ce671ec2198c70f8d811d863e0c662902526023bac0d98b8323e53e0e6c08b211736399c7b086631d8640949808eeb03661d547c18f610cc64c0477581b317f2387c94891f107aa45aca584f839f061f2c7d894171eaa474499592d91f2e32ec61e8727205a460a7c1ce1f23e228c48e9516ba73240545908b9b1b564b5c6128bf9177e208c8b5813f230620a47c18f212a2610e44d38141182e4574906911d220a36ec3569124a523309472f898f2a2620a48c153d99ec2198c7618f80a75f51247b093af1f16310c7f993d925223d84a248f8b1fe654b492f8e5f131e28c48c191d3207e301c61288292a26408ca59525f9c3e331492f8c8f1d5e3f54484801518f54a467a792911cbe515c5dc52919886331470e925f191e3abc7ea8909002a31ee63d929121d152ce1118c0aaa5b54b45188f8caa5b4aeca968f371ec2198c761552d9ec251247c58ff32a5a387c92f87cb191e4c7c48487c929664eb48eb552d9f623d84331952d1dd6387c6628df123da1f2c647931f0f9238a489d88a920ee38147158f5b1f3a460ca40931ca3db387c66291ec97e7301c5f953ad86aa4eb29eccf610cc64f647618f4f28924ebc62192bb1e6e4784a758e111e514f669d78c4327b24aea7dfd1e11ec2198c7cb8f3f230a3efa9ecce1f23c23d84a248f8b1fe6198c9ec898f230638947618f36a7b3387c8f08f611f163fcc3318ec31e6e4f647948e25209e460c0d78a231c3e474c7aa858d23a214cc81087c9191e47c2742d1e11ec2198c5cd8b9724ca3a12a75d1e11ec23e2c7f98f3727b2413c0d78fb0a09f2e5c5fc8f3124e63534231904f1ecd38969ec82a90c5e2e5c7988f67254f35349394e29a63e38a468092a71da6389489e4f299ec23e2c7f9866327b23bac79494eb24e54ebe7b08663275e395c59094491ec2198c7798c851642386c70f8cc51d92460c7048c191b02437c85e91ef19ea397c8d78d45229e51fc7ce8dc91cfa340c5d650df97f23b248c18e1f21be28c47c650df998a319463191ef0f963abc89a80150a02437c7d891d70282225c6f04e09998a387c5c191ef19ea2ce49d04e1b9ec2198c7618f809de73d3c7618f811b022fe48d28c291f1a24647798e5f229e386c7d84ef3985233146328c631de61f2c7579135002a140470490df1f62460c97a814122f14ebe7619024a17b319463187cb1d5e44d400a850121792e0e6628c8518ca318c3e58eaf226a005428090bc9d93331470f8ec9131e1404a0f91ee9caf51247b086631cae3d843318b83275e3064a24928d16423604a1c8f610cc64ebca248d8118324a3470f898f1d0e3b1c9808eeb0e5e06cc7eb946f23e13a1e9468e1f131e1cbc7eb8f8ca873460ca1c8e5f146235148a7947f1f3a37247c68e7d1a061b8c7439234a8732c841f48f610cc63b0c79b8e1f29622efc2b194391f3a35146f3923d0df634ea5c1cec32049395e7a78ec31f0240946c091a518523e3472b91831706397ca3f8fb127764a2a5c1cf4f1f1a395c8c18e1d16422e0c3e58c5302823ec2629cd45229e51fc6298f9c9caf2c841f48c191c3a06f47eb8fb11cae23344e58efd2a2a3e72a1cd2c902ba37b4a1c80069d8f263c9448ec722fe0cf477f84b12a0e14cc5bb4ec7931e387c89d92b10f960d6c29991f118f2541aa58cf610cc63b0c79b90ed17de52c4647952d1d8e3baa9d7d449251a4ebc9e39182a8df3bfc87c53afa75e28c459c946ea75f2c847b08663275e360498e8c390ac6461c70f8b2119b638a47a98d011c5235949fc8e7d1f3a3f8472b945f20e93d4e3e585c723e241d496481b31cae3e747a98fe12609461e9d08bbf1c3e2c845c19187191e440c9958f1106aa54629d7cf3f0e4e3e5a9e3ce1f278e263c70f95250e5e3f5c9d753c7a1da43c464793c71f42339a9d7d13b0346171c9d74fd797060cf47eb5287a73240529d7c563275d2ee67d89183184a20a460390232a26464e111928a9c374eec6f1928aa51b3d843318ec31f014ebe710872f131e4ebaa92cd011c52388439787952a4951267b0866328924a347618e1b23262ee47c09287246e331c7e08c3f001948de7b086631d86464c5d792d917722f247c052879ec2198ca248ec3204a4a1c9469193175e4b6491b8bb91e863e025dcccc3171e4fb46478bb90f715126a248cb5176640f47f68b871806491a5d9ccb51e9e51245d992bb1c1e3f9c28c8fb09fcf32d48d24e0fa3c238f47b086631e6a4a7c8c18e0f19f63f9a629cdc918a63ffa67dcc8519f532d6a2492bb196a40f47f6876526fa3d8a72dcac91cb5))) (q (q (ReplayFast.packedGroup 6 0x336e67f8c3d19b63efc7908f5499ff336c6648e17198637c467f8b5f03463a9463d8bdd190a37ca752d1e11f7e3a940158f610cc63b0c79b8cdb19863efc7428d011e422ea49d791d1144644a4a3e92730f9620349ea93f89d4b3a948c14cff9992512498f8b9319fe44f462294d127de44729fcd3f91f393c865fd8e67289230940d78f210872502c9f7911c99b7478466d91831d4a3efc70b8cc326ba00345aa8ea31d16364c63d4ea58c5e1c9c7b35165a892457ea89878f0d26447266dccdb187a385c66193ed001a323c67a900098ff06f48fa4cdb99f61b5c680802b19b6330c70b8ffd199237c4a3e87cb07aa323c77f92432a2e31fc8af91651d4a242400684b1226e44f48998fe324020c4c0c88c891a6234bc6ba8b131db2487a67fccff1c5a3b4a9d7ccdb20013c8e73395131e46399ca898cdb23a5544e6128bfd10522acca894f239eaa30f27edce171fb62e3aa24cf610cc6512479193af2312399c8ae94ab1d863cdc7ff8bdb164239047a78b9b29224ebc7ff8f6128923c8c8c48e6722ba198ca558dd117fe48347618f3717b62c8425291831c823d3c7c6833d173649ec7e493011cd62bd47758e791f8e384c3aa80731a4634846938e5f22e643eaa48d2491f612f6e6e88bff241a2f345ed927329222f145e18bc7222e37445ff920d17b64c04735927b15ea3f1c60e9119223e2dbc657511f974a447a88bcc2924f6445c93191bf175e37143028c1d1aee480c7e34e419ec2198c7618e41204937165d78bc30c0a3712720cf6128923c8c9d7915d2312399c6e88bff241a3ffc5908b9b24f612948c186631c822f6c9808af51dd63f1c70a8b7d1cbe307488c872f1b5e1d547f8890907263e6c8d8950718f2350a7ffcf610cc63b0c81291a51ec2198c8ae91891cce4ebc6e88bff1d863cdc5e694ab1ffe4ebc59092a7275e45745ff8f6128923c8c5908b9b1ba246247338e6b241a392461590e71cce37445ff920d17b64b5c98e89a7282e49e4a684c2b97fe37447e3911d18562abc61152a7894a460a7ffd27305165344a0b931ca2bb51246c0512197b62e6c8905189a57647847b093af28923e2c7f98bff1ba246247a7915d1ffe14647d84fff9aee3ffc7b3515da34a46268f08f610cc63b0c79b944923123e2c7f993af1e4645747108e99254d45768f08f61275e51248c48f8b1fe62ffc6e8915d23c23d843318ec31e6e4ebca2491891f163fcc7918e21177e41e43978e491c423744a928c3d0aa252e472f90e71e2e464c92c911ca97339245ff8bdb17363744a5c8fc720022df434b911b024e2bd48908c2aa0f33cd48c1515d9ece35dc12485291f7e38848c195250aa230f48c18e5f22ba1e4c83c8f1726d6496488e4e999d32396c7b086631d863cdc5bd8519183a307c5c08b7b183a2ffc6e88bdb173649ec5be91191cb62df460f8e5f1c423d843318ec31e6e52442a88e75081a049c92b8ba503ce447c93b8e7f1f3939d62a88b7d183e307472f872f1c9238845ff8dd1279e39d48188e531f3a4eb497991b71cb2514a5c0cf6703922e0472f8e4929221544962899524e63f347ce8c0d1b4a214497952c59cbe1cbc7108bff1ba24f3c90692c518a23ec4729903f1cf2474c82895191a32171c7458393265e51c274ccf3523053f3639792c905f63f325bdce2117fe37447b086631aee35147b38b7b1f3a49ec74c9030a54f47847df8bbf04923d9a5dfcfbf177e4a9a88dd3cf29a24c7460b911b247246546e4902920ea39f49e885c6a3133d843318ec3204a4ebc59091891f264cb49d78b21231212948c18b9b27b22ffc7b094491e4649ec3318e3d1cbe1cbc7108c6518c6365487690f1226a3e6c8db81a32a0e41d463b8e0b212d38f659084a523061cbc7108e3d253e351474c87551f3a37b484b4f939e9e3ffc28c8fb09fff12948c18d45229e3e746f18f931ffd46268d293af1642129499693af27b2460c39791891eaa518461e4c2b97b62e6c873911d1f8e30ac57a9112a31337447b086631e2e447498e92f904464e4c81f918927323e7473c8eeb202a38ac31c81311c2a509c8b18f98a65b4cb465c5193894a4dac8c1952518794cb699693af27b237448c98b21275e4f645ff8f6128923c8c5cd86632512129493d91830e5e39d48258ff0a5134ebc59084a51ec2198c99693d9275e2f6ca248f2316424c7494494d106aa305c8918e211ba238f48c190e729724a7c91c8bc916fa1d5488c8f3f2a1637248cb839316f241d28c9cf4f23263ec2825cf610cc6158c8254e75894a460c3978e211212068c1c991b71d32397c73a4e99872646dc0d18e99094a460c3978c2916fe2ffc6e88e3d1f8e4a7c57a9021279e4ac46d692b721c248ec95e8dc91aae3ee25dfcbbf069e2fba891cf610cc62ffc6e88b21094a3c5c111889726d6460c8e8911d1792146479f92812572405288ecc1725f24472996d3d9265a4f649d78bff1ba248347208f610cc652ac5e68b2128923c8c5cd912327b24ebc5ff8dd1241a39047b0866316424c0477590b3094a460a891d24922461294614927b2306498c8598eeb0c0a2ebc8828c391f61448e59091232a4a3d5461e5123894a460a996ccb91e9e3d8433193af1d863cdc9968fb0975f2ebc5e3911d1bc6448a92cce7f27263e72924cbff1ba22f6c96b924924b2038488d85191bb9) (ReplayFast.packedGroup 6 0x321c6f59017198a365c9135017a892324c64a8d811f02467495d9273202e479c6218e1d132a2ed45fc93090f9235bc76b91db172e13a4a7681491e62460c90794fd241636ec6dc8dd5035e2d4410b91e31cce4b247e24f819ec2198c7c094491e8a36aa7c0cec31f0136ae6c08bbd1b563d843318ec3204a3cdc70e94251b0251247e1942b1e9e0d54a505425a6023bac0d994251f2e36047b0866326023bac0d98e1d17f226545bb93d31212068c7a78c8f1bea47c27cbd2711f2e4b5c4848c8f23e2397ca638c5b1bea068a62dcd8118b6343482e52d7a89237aca624dab977a36045908b9b1b563d843318ec3204a2fe479b8e1d1f624b5c7a68d81289250ac08f8223124252841aa928a9e9b4c04775942523ae3d345f99271134e3e5c2b6920ea84b51246f5942523cd49ce5de8f611c0249ca8edcc951b0235bc76b82a9172e3cc48ed8e251ec2380276bcc931dae3f4c331934721b9479ea248deb23cd334666891d6a85750ac6c04b77a89236044ca8bf91bd63d843318b771b9653147754b779b022f349e78b769e9b36048eb8fb1112e3d326eccdd91b0351246c093091e0a524c5af8deb190e489c9d28cc71b2d4e969d2947321b94e9664a8c931b0235bc9d290d51ece0d3c9d24f6784923d9a6c0d3a51b022c84874944920c63e7470c94ef16425344a248c870e5e42fca288909072619b41c28f9b16f24222a68d4d118923514926851928395346a689383234943a62529182a74b51246498c95274a3d8433190e917ba36046f891831c46385c5908c2510525304a89944b1db605046f1902f2515544e61291a51566544c911878f2239385ea608bb71f62512c7a74e239c4637c48c18e1719862c84800915f290630f48e98c2910523b6c0a08de3205e302c7c64bdd9d864092874cf610cc63b0c7c053a59e0a4e9487487cb1886524c70b8cc317ba33d46f95493a8923674a4954c19c2e330c51894c107aa323c00691709be351247118e17198637c46438d011f421f2c92190e3226e27fc9e54d019a02385c6618b2120023d5c61e83e921f24b0c60c8ba91f8143e666190f92276263c3e594c0a2bf43e4a25915f23a543e67a78f8c9be751247118c87198637cc87c4d01a892388c6438df11986340401594c10f96490c89b4bbd977a5122649cc932891388e7119448992b3254a24d2bb289233fc7df8bff1bae47847c58f671aee0cfca2292f9179a009c88e52f9a5f23efa7c5d2bb19fe3efc5ff94491bae312498e92f91f862f327dfcfbf23c23d847c58ff3190a399ca248cff1bae33ec7df8f611f163fcc6428e67289233fc7328c4919722edc60184a5248e460c65894d099f73d9c65c8d7718062edca258cfb23053efe7df8c85164233fca248c49176e1e3c349911c990b3d846428f8b1fe64aeca248cff1cca47845fb8cb91e6a4bfc8c18f6718922edc92394d1281632c265cccff289202dc19f8bb69f7f3efc67f91e104920d3c7b34c85990a33fca248b21197231245db8f610cc633fca248bf71d863cdc59084a52306312473280b7069e4e649238bef202a4ae4a684c859f7e33fc8f08249069e3d9a5dbcf55176d33fea248cff190a047c7e18fb0990b3214959935319fe3f5495d4c85a89233fc642811f1f863ec2642d353256633fc7b08663190a38447619024a56733fca2492b319fe48549a98c1719fe51247b08663164254746ef8c16aa3b3d548e98ec31e6e512ca8e932b2306397c8e88e1d119a3f5a959c11f1f863ec290ad2151f7d4d4e7b086631d863e0260bcc1719fd3f0e01381b91815305e60b92baa657512499593531f853f56a248bf91baa3d843318bcd1d863cdc93992b31fa938466628f610cc64c047758e1103663a348f98501283d305ea248bf91baa305ca249445004e302c98e4c17979a4be290ad4491ec2198c90a8ec31e6d4be6a2492f9182e4c74959910499ff33fc95d4ddfa892377c4d8914f298e2c847df4cff99fe310c6c094491992330c70b944b23062e3c7338e85190a2ff45f491d319ea31fc98f87ca9d0b2e3c7338e17289247847b086631d0a2ff45d48c191f7e2fec51191291d863cdc9398d4d280e188c7b35407a80e475260cd44b2306330c6648df1164254749c18e5f1f3a530417d87cb2486306475993ca9833306489d4bfd985226c49618bfd1a692e3ea24944b2306385c6618cc9171e3ff481f8eb718fe4ac48e98e6513623a2281fce17198640fc5c78fbf17f65124a259183185239944d892c3035e488c6a29281248e39147788c0b1f3a40548eb93ed1f1a515c4e585870bc646645aa503fa07e323c00693eca07f33d48e94b8f998651245908b8f2a3a323c72f94c097532ea47aa91d09817302c81f4cffa5763d8467f8d8128923d843318ec31f02338c7918e671c2e330c6f88cc9289239949d08e67198600ac36b94c10f963bfc5c99517096241746bf9286a74330f47aa9399202a161c9d093cb1f421d747864f239e46460a671ce1719863d843318ec31e6e2e3c64794c119c6330c7ed4ce3a306338c3938b2099c733d467181b318ea31c492e8cc9289239948d78d0119d646b4642842917de45f480387b3246243fc3dc8b55078e242c8ff92451b2642bc6c68d8e99ff3e2c6218ff319fe30f466d91651992385c6619001037a33d43e5931f23e945968c191651ea9)) (q (ReplayFast.packedGroup 3 0x36047b086631f863ec49808e6b1dd6302c9c98f9d1bde51dc0d194c4a4c7498c5cd912124f62eda7e1cd811f623f0c7a7942b2892220c6f58f6b06aa38846c992989f633e046c08b211f62460c9248d811bb237445ff8f811642460c9068fb122422bd498e85191f8d49265cd9248a3073e046c0944916423ec425291831d8615447338df71242047c11191d72516220c29994611d52424c739864d04ca276473c91af1eba2de49654ec397fe37446c08bbd1f022c8425291831ec2198c7618f3717923604a248e671bee33425e4cbcd24e22f225ffcf8117fe36026e8cf811ba236027c0d4491f023c145af8c432612) (ReplayFast.packedGroup 2 0x95d8bbd1ba23e0464a91e723a24dac7aa4bbd977a49ca8f3cc9323cd4dae9b58d809ba336046e88bff17993e067c090e51b0132563e78d8099272ef46498c9523392ef66e88d81177a37645ff8f8116423ec461c8fc3179a44149318dd12892)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1040000002000040040050200010000000440000020040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1040000002000040040050200010000000440000020040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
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
  have b68 : plus l z d 68 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 68 = true ↔ _s 3 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b76 : plus l z d 76 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ _s 11 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b87 : plus l z d 87 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j4.mp) (eq.mp a))
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j8.mpr trivial)
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  exact peel_all [9,34,58,66,77,102,106,136,153,160,162,174,186,205,234,240] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b38,b51,b53,b68,b76,b80,b81,b87,b93,b102,b117,b120]) rfl
