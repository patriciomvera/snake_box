import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4358523)) (leaf 4587977)) (.fork (leaf 56548065) (leaf 4235779))) (.fork (.fork (.fork (leaf 4227425) (leaf 4268551)) (leaf 96218475782191)) (.fork (leaf 110511187435657) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 53328528744465)) (leaf 4391289)) (.fork (leaf 1049843277800734667185862017064) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 1030033818471898054197563752480)) (leaf 4243739)) (.fork (leaf 35737953558581) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 66528037642341)) (leaf 45501833335)) (.fork (leaf 70927023349823) (leaf 53401953))) (.fork (.fork (.fork (leaf 54696447) (leaf 110512261243017)) (leaf 4227357)) (.fork (leaf 48856629288) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 56875785)) (leaf 53942691)) (.fork (leaf 96214716899371) (leaf 55417431))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 48185458718)) (.fork (leaf 35737416605737) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473287) (leaf 66526963769429)) (leaf 98416693764227)) (.fork (leaf 4473237) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 120406926254107)) (leaf 118211393167559)) (.fork (leaf 132506789388457) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 53332287348821)) (leaf 140200686117039)) (.fork (leaf 57105189) (leaf 470624609051))) (.fork (.fork (leaf 55530505183301) (leaf 15976151900248694787)) (.fork (leaf 114912858284177) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 14844950634499)) (leaf 114912455172233)) (.fork (leaf 55528894341157) (leaf 478410187567))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 54499815)) (leaf 4407803)) (.fork (leaf 4432411) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 5021876)) (leaf 55056939)) (.fork (leaf 4432411) (leaf 56335047))) (.fork (.fork (leaf 42682916941) (leaf 4227441)) (.fork (leaf 457066963705) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 53332690001999)) (leaf 58384717)) (.fork (leaf 130303739125805) (leaf 53746059))) (.fork (.fork (.fork (leaf 4506029) (leaf 69827109511223)) (leaf 871577492225609516479488393296)) (.fork (leaf 132505178595533) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 461630923525)) (leaf 454248047345)) (.fork (leaf 50601672770) (leaf 4522489))) (.fork (.fork (.fork (leaf 53926305) (leaf 4456849)) (leaf 4506063)) (.fork (leaf 132507057627309) (leaf 4407683))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4489713)) (leaf 4555181)) (.fork (leaf 4276505) (leaf 4227345))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 119311441666201)) (leaf 792339655980340863884071403552)) (.fork (leaf 4555177) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 97318389293101)) (leaf 52231030431771)) (.fork (leaf 128106594902153) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 4424097) (leaf 125907840344261)) (.fork (leaf 53331750395977) (leaf 132506789388489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 443375084243)) (leaf 4309253)) (.fork (leaf 4358513) (leaf 58384695))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 836910939368709853920291733522)) (leaf 53582199)) (.fork (leaf 99517816021045) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 44535522664463)) (leaf 70927023743073)) (.fork (leaf 45636067449) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 47832447049751) (leaf 472369652513)) (.fork (leaf 615) (leaf 92919001391241))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 4358445)) (leaf 4325661)) (.fork (leaf 140203907735727) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 56367819) (leaf 4456903)) (leaf 1178595087991454503742496538716)) (.fork (leaf 35738356211759) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 86322064891931)) (leaf 802244386511814691661852196868)) (.fork (leaf 130303739076653) (leaf 141304358985967))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 62129722466349)) (.fork (leaf 827006209981051255601953816590) (leaf 133605898084451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 50064736314)) (leaf 46732801122309)) (.fork (leaf 54663675) (leaf 55777923))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 66524279119897)) (leaf 85218258313243)) (.fork (leaf 1228113899115946189564484649072) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 136903762043093)) (leaf 1158785629363639204299945443412)) (.fork (leaf 95115071037453) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 56924943)) (leaf 56351433)) (.fork (leaf 106114751783085) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 66524279136309)) (leaf 53331750412361)) (.fork (leaf 100617059377319) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 4489723) (leaf 4309255)) (leaf 463241732871)) (.fork (leaf 4497955) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 1049843277800703140339202981928)) (leaf 1030033819615609697566438064160)) (.fork (leaf 1005271995260933923337441165334) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 136905372803241) (leaf 58384727)) (.fork (leaf 124801482793059) (leaf 48934106603545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 88520954912905)) (leaf 52822711)) (.fork (leaf 623) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4506097) (leaf 4374849)) (leaf 25839664226311)) (.fork (leaf 112711552868493) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 4342041)) (leaf 62128917192777)) (.fork (leaf 128107132035271) (leaf 62129856700463))) (.fork (.fork (leaf 122) (leaf 43488321625)) (.fork (leaf 4210967) (leaf 4391293))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4325753)) (leaf 106114751766673)) (.fork (leaf 57662313) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 53332287348761)) (leaf 4506085)) (.fork (leaf 458812007165) (leaf 70926621139033)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 88521357615247)) (leaf 841863303177095435342177665044)) (.fork (leaf 464449839883) (leaf 62127843418185))) (.fork (.fork (leaf 4424177) (leaf 141304358969537)) (.fork (leaf 53778831) (leaf 140203773255855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 911196409186092210183895384112)) (leaf 124808194449539)) (.fork (leaf 1119166711812874212685653246020) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 455724622579) (leaf 99509896421429)) (leaf 473980461859)) (.fork (leaf 53332287348809) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4538831)) (leaf 53330676293649)) (.fork (leaf 53332689936415) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 4538779) (leaf 4473257)) (leaf 141304358985919)) (.fork (leaf 80814775779332) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 107212249784323)) (leaf 1084509830362490931464203714614)) (.fork (leaf 4522423) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 42145980485) (leaf 132507057823917)) (leaf 4301323)) (.fork (leaf 593) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 65427854876743)) (leaf 56892171)) (.fork (leaf 88521223381137) (leaf 4587991))) (.fork (.fork (leaf 4587973) (leaf 4424117)) (.fork (leaf 4227353) (leaf 95118293082253))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 57990033)) (leaf 128106595147973)) (.fork (leaf 812149115309177476872504115208) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 62129454243913)) (leaf 470758843163)) (.fork (leaf 88521223397517) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 30239724216359)) (leaf 55958169)) (.fork (leaf 44535523123217) (leaf 4243757))) (.fork (.fork (leaf 4538769) (leaf 4538755)) (.fork (leaf 4309361) (leaf 648721082183211673325238550535))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 42334217674757)) (leaf 46843117578)) (.fork (leaf 64328477483107) (leaf 57826173))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 871577492225609516479219892256)) (leaf 57269049)) (.fork (leaf 4424149) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 46173003905)) (leaf 103915996749877)) (.fork (leaf 52212482138) (leaf 132506789404873))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 96217938927759)) (.fork (leaf 68725718556749) (leaf 1049828770395719859609753681960))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 124807791796355)) (leaf 1015176725534081272640691126410)) (.fork (leaf 7194383321030331514884) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 66528037642313)) (leaf 4210991)) (.fork (leaf 121509793800269) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 21442020302851)) (leaf 130304007577645)) (.fork (leaf 44) (leaf 4243813))) (.fork (.fork (.fork (leaf 4571543) (leaf 585)) (leaf 812149115899509319876720771140)) (.fork (leaf 68727329169461) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 127008828350631)) (leaf 443509318355)) (.fork (leaf 4489679) (leaf 4243789))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 66528305913909)) (leaf 69826438291503)) (.fork (leaf 55073325) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 55040553)) (leaf 53332689952847)) (.fork (leaf 66527500738601) (leaf 69825364353055))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 4276563)) (.fork (leaf 68726792233005) (leaf 4456951))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 70926621089889)) (leaf 53332690001951)) (.fork (leaf 42334217707533) (leaf 56711925))) (.fork (.fork (.fork (leaf 53598585) (leaf 29139004465157)) (leaf 118209782210711)) (.fork (leaf 136901614297269) (leaf 133606166782051)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 96211495673871)) (leaf 114912858317001)) (.fork (leaf 35737416622125) (leaf 51129237069837))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 55827081)) (.fork (leaf 72019286728707) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 46574649350)) (leaf 1138976170883411369896697167948)) (.fork (leaf 136905641205941) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 931005867666333557036501762104)) (leaf 1119161876109595754168954421316)) (.fork (leaf 85214231748619) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 35736342732825)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4456905) (leaf 54319569))) (.fork (.fork (leaf 53565813) (leaf 467805692693)) (.fork (leaf 645) (leaf 708149458509379421723259224078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 52642485)) (leaf 140204578857083)) (.fork (leaf 4292909) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 4538837) (leaf 57629541)) (leaf 140204444672231)) (.fork (leaf 62127843385361) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 2163392811492445440261135065858036871672676356)) (leaf 4210999)) (.fork (leaf 99516339658901) (leaf 58384765))) (.fork (.fork (.fork (leaf 4571523) (leaf 841863304062557166928214392852)) (leaf 476799378221)) (.fork (leaf 56531679) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 67626072694811)) (leaf 69827243532351)) (.fork (leaf 132506789404841) (leaf 133))) (.fork (.fork (.fork (leaf 55450203) (leaf 1129071441495734758279226654792)) (leaf 732911280207620468745741565960)) (.fork (leaf 4555201) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 48934106112023)) (leaf 112705109843981)) (.fork (leaf 69827109511271) (leaf 12645390409731))) (.fork (.fork (leaf 4424109) (leaf 452771472107)) (.fork (leaf 58186665) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 140204444672215)) (leaf 66526426865737)) (.fork (leaf 62125695672361) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 1158785629363652716749034913876)) (leaf 4456945)) (.fork (leaf 101716972740661) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 649)) (leaf 48933703852103)) (.fork (leaf 443643552467) (leaf 58384657))) (.fork (.fork (leaf 49796268086) (leaf 68725718491165)) (.fork (leaf 434515632827) (leaf 53332555735117))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4555237)) (leaf 120407194820635)) (.fork (leaf 464852542219) (leaf 442032743119))) (.fork (.fork (.fork (leaf 54352341) (leaf 458677773053)) (leaf 35736342700049)) (.fork (leaf 473846227747) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 106115557138605)) (leaf 4571537)) (.fork (leaf 1158785629363652716749034520660) (leaf 4260121))) (.fork (.fork (leaf 107211712913411) (leaf 4342113)) (.fork (leaf 57645927) (leaf 51133264076869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4588003)) (leaf 132505178546321)) (.fork (leaf 4276601) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 53762445)) (leaf 56138415)) (.fork (leaf 141303956250817) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 16084304263614980227)) (leaf 121510330736837)) (.fork (leaf 117111747322053) (leaf 451160662759))) (.fork (.fork (.fork (leaf 4407775) (leaf 4489665)) (leaf 5218911)) (.fork (leaf 1129071441495703231432567619656) (leaf 132504104607917))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 438945358537)) (leaf 4538785)) (.fork (leaf 141304358985951) (leaf 62129856897103))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 4276569)) (leaf 125909315919971)) (.fork (leaf 58384761) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 72018481422339)) (leaf 99513654485013)) (.fork (leaf 641) (leaf 53328528777233))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 742796666782183246296282071052)) (.fork (leaf 54303183) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 45099130993)) (leaf 911196408632676376074215096368)) (.fork (leaf 53205321) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 470893077275) (leaf 54843921)) (leaf 31339772813337)) (.fork (leaf 4211023) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 136904835915945)) (leaf 105015105904687)) (.fork (leaf 56187573) (leaf 463107498759))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 440690401997)) (.fork (leaf 24740152582149) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 72019286745091)) (leaf 4456961)) (.fork (leaf 4530727) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 70926889590881)) (leaf 24740957888517)) (.fork (leaf 871577492225609516479488393248) (leaf 4571553)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 62125695688749)) (leaf 4596271)) (.fork (leaf 4325697) (leaf 125906229502117))) (.fork (.fork (leaf 132503030849709) (leaf 4456919)) (.fork (leaf 4506061) (leaf 47830836387863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4243717)) (leaf 44535388905541)) (.fork (leaf 47834058006599) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 18144022454287)) (leaf 846815668756404478836625424406)) (.fork (leaf 85214097530891) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 127005338443943)) (leaf 461765157637)) (.fork (leaf 53330676293663) (leaf 64328208916533))) (.fork (.fork (leaf 59930162520133) (leaf 4325657)) (.fork (leaf 54532587) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 4211019)) (leaf 639)) (.fork (leaf 4571529) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 435992208065) (leaf 56515293)) (leaf 58384669)) (.fork (leaf 4342047) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 117110136348821)) (leaf 1109271653573455062324326301760)) (.fork (leaf 53332555767837) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 55614063) (leaf 5021748)) (.fork (leaf 54494462076) (leaf 1030033819615609698665949691936))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 4489645)) (leaf 119307280490633)) (.fork (leaf 673482905652448238364382035976) (leaf 4325687))) (.fork (.fork (.fork (leaf 4227393) (leaf 4358455)) (leaf 67626341195803)) (.fork (leaf 30238247673863) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 4563499)) (leaf 653)) (.fork (leaf 58022805) (leaf 4440549))) (.fork (.fork (leaf 40132468775) (leaf 132507191861423)) (.fork (leaf 122606352326811) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 767577834835439091427274276902)) (leaf 4276521)) (.fork (leaf 137997233119323) (leaf 39192829977))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 53975463)) (leaf 851768033450220264447797690392)) (.fork (leaf 52883652708) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 53331750412305)) (leaf 18144022437905)) (.fork (leaf 95117218521101) (leaf 55810695))) (.fork (.fork (leaf 130307497500845) (leaf 475322802985)) (.fork (leaf 4497955) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 688339999733990172990103502854)) (leaf 132507192058031)) (.fork (leaf 4374801) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 673) (leaf 693292363247137775041065943048)) (leaf 53332287332425)) (.fork (leaf 437334549187) (leaf 1183547452611514839356069363806)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 822053844696854088489839919116)) (leaf 58384685)) (.fork (leaf 58384725) (leaf 4456897))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 473711993635)) (leaf 114912455598217)) (.fork (leaf 437603017411) (leaf 42951385169))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 53286355050)) (leaf 69823350956063)) (.fork (leaf 444985893593) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 4260137) (leaf 437468783299)) (leaf 1129071441495734758279361364040)) (.fork (leaf 46734143692805) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 46734412161093)) (leaf 56628003282983)) (.fork (leaf 693292364427837485998026178580) (leaf 24740957921293))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 55024167)) (.fork (leaf 4538839) (leaf 53331750363153))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 1163730740281207899548793618518)) (leaf 55253571)) (.fork (leaf 453979579121) (leaf 4473289))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 464584073995)) (leaf 57731273269289)) (.fork (leaf 458543538941) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 140204578889967)) (leaf 445254361817)) (.fork (leaf 66526426865689) (leaf 97318524526737))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 136904835915977)) (.fork (leaf 58384647) (leaf 72019286777859))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 127008827564131)) (leaf 439079592649)) (.fork (leaf 4587981) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 57285435) (leaf 732911281978543932467369508872)) (leaf 4268551)) (.fork (leaf 70926889525345) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 53025075)) (leaf 4456953)) (.fork (leaf 4374813) (leaf 5014111))) (.fork (.fork (leaf 31339772813353) (leaf 88521357615255)) (.fork (leaf 4456887) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 40266702889)) (leaf 98)) (.fork (leaf 1252872095844639916863203786938) (leaf 4424141))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 138005287166179)) (leaf 53331750412365)) (.fork (leaf 931005867408065628105368862776) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 673482905652448238364382052364)) (leaf 629)) (.fork (leaf 134706081079523) (leaf 4456873))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 140204577906811)) (leaf 62128917192781)) (.fork (leaf 86322065793051) (leaf 4342045))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 97318390276241)) (leaf 4587989)) (.fork (leaf 1124119076801860423673539772486) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 4588005) (leaf 51129505521691)) (leaf 54680061)) (.fork (leaf 4243835) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 68727732084829)) (leaf 4489675)) (.fork (leaf 439213826761) (leaf 57252663))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 117110136316053)) (.fork (leaf 99517413531813) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 1143928535577249675704961974350)) (leaf 105015105675311)) (.fork (leaf 822053845287203943693542834188) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 58384705)) (leaf 1138976170883411369896696709196)) (.fork (leaf 583) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4571575)) (leaf 85214231765019)) (.fork (leaf 69823216672815) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 4571585) (leaf 4522419)) (.fork (leaf 767577834835439090877182820374) (leaf 53385567))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 114912724066501)) (leaf 4292939)) (.fork (leaf 4440475) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 136904835899561)) (leaf 435857973953)) (.fork (leaf 56628003266567) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 68726792429613)) (leaf 4555235)) (.fork (leaf 4588027) (leaf 96210421866511))) (.fork (.fork (leaf 4325683) (leaf 460288582399)) (.fork (leaf 138005018599603) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 802244385921482852506127581188)) (leaf 54876693)) (.fork (leaf 732911281978543932467369525284) (leaf 43085619283))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4456841)) (leaf 132506789159081)) (.fork (leaf 4210951) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4292973)) (leaf 4358525)) (.fork (leaf 70926889607261) (leaf 4424081))) (.fork (.fork (.fork (leaf 43756789853) (leaf 47832447000599)) (leaf 673482905652448238364382052360)) (.fork (leaf 80823433846787) (leaf 4555249))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 970595771292620742025836265480)) (leaf 136905775440087)) (.fork (leaf 58203051) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 4325757) (leaf 4571567)) (leaf 14844816416771)) (.fork (leaf 4424105) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 58384737)) (leaf 103915996995637)) (.fork (leaf 25840603750407) (leaf 53188935))) (.fork (.fork (leaf 136901614280873) (leaf 172)) (.fork (leaf 5014110) (leaf 70927023743041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 56154801)) (leaf 35736342749201)) (.fork (leaf 1178595087991454503741959667804) (leaf 4358465))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 125909316690019)) (leaf 1084509830362490931463398277174)) (.fork (leaf 53959077) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 15971647750865510403)) (leaf 58383297)) (.fork (leaf 68727060930605) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 4571561) (leaf 85221614641283)) (.fork (leaf 4424165) (leaf 56629748359175))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 70926084087889)) (leaf 53332555767885)) (.fork (leaf 575) (leaf 55990941))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 1262776220732490710621275799678)) (leaf 55433817)) (.fork (leaf 101716973658265) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 53332287234073)) (leaf 95115071070253)) (.fork (leaf 29138736029701) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 88521357598865) (leaf 26941189365777)) (.fork (leaf 29140078370853) (leaf 88521223397525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 57072417)) (leaf 57731273482279)) (.fork (leaf 51407077454) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4465183)) (leaf 4440493)) (.fork (leaf 70927023611969) (leaf 17044242358287)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 53331750395921)) (leaf 822024830477183337389646970892)) (.fork (leaf 53008689) (leaf 1138976170883411369896294056012))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 58384767)) (leaf 70927023808625)) (.fork (leaf 792339658304644129070137081888) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4243741)) (leaf 53332690018385)) (.fork (leaf 647) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 87421711769627)) (leaf 141303956300009)) (.fork (leaf 138003407855771) (leaf 1208304440340565946931072008296)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 4243781)) (leaf 30238650343447)) (.fork (leaf 132503030833297) (leaf 120406925860891))) (.fork (.fork (leaf 66527500754985) (leaf 69825498701855)) (.fork (leaf 62129453998121) (leaf 441898509007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 76424849481731)) (leaf 57730333810761)) (.fork (leaf 461496689413) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4243787) (leaf 633)) (leaf 106114751766697)) (.fork (leaf 56908557) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 577)) (leaf 101717107974313)) (.fork (leaf 136905775308983) (leaf 51272843340))) (.fork (.fork (leaf 134702591025205) (leaf 52228882915351)) (.fork (leaf 822053845287203943693542785036) (leaf 4374811))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 625)) (leaf 4260161)) (.fork (leaf 48051224604) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 476933612333) (leaf 33538661785629)) (leaf 1064700371882249584611865968782)) (.fork (leaf 66527500755017) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 443777786579)) (leaf 599)) (.fork (leaf 56630687948871) (leaf 4456855))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 62128917192783)) (.fork (leaf 99509627953173) (leaf 58384753))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 65427989127267)) (leaf 464718308107)) (.fork (leaf 792339658304644129070137147440) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 54139323) (leaf 643)) (leaf 70926889394241)) (.fork (leaf 68727597867061) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 62126769446957)) (leaf 4522491)) (.fork (leaf 140204578660475) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 138003542139035)) (leaf 4506089)) (.fork (leaf 1228113899115955198964373258352) (leaf 53614971))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 55630449)) (leaf 1143928535060736335292688089166)) (.fork (leaf 44535388905489) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 58384681) (leaf 1228113899115955198962762645616)) (leaf 87421577486363)) (.fork (leaf 935920755438411884356153589818) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 1247920940039705221737177874552)) (leaf 134705544077493)) (.fork (leaf 53823291506) (leaf 41743278143))) (.fork (.fork (leaf 70926889525313) (leaf 1247920940039705221737177612408)) (.fork (leaf 812149115899509316028228730888) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 136904835670185)) (leaf 40669405231)) (.fork (leaf 4571573) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 47380054034)) (leaf 455590388467)) (.fork (leaf 655) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 70927023808609)) (leaf 931005867666333555936184696888)) (.fork (leaf 4407767) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 58384741) (leaf 53332555735073)) (.fork (leaf 940910596906454227163330347068) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4227369)) (leaf 4530727)) (.fork (leaf 106113677861009) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 4407727) (leaf 7129)) (leaf 56630151028807)) (.fork (leaf 136905372803273) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4260209)) (leaf 250)) (.fork (leaf 120406926319643) (leaf 4456911))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 66526963769417)) (.fork (leaf 4505993) (leaf 51132727140421))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 35736342749209)) (leaf 70926889607285)) (.fork (leaf 4243837) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 53332555702301)) (leaf 4456865)) (.fork (leaf 58399683) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 445120127705)) (leaf 436126442177)) (.fork (leaf 1079557465668652625655670014100) (leaf 437737251523))) (.fork (.fork (.fork (leaf 4440523) (leaf 4555257)) (leaf 96218744414255)) (.fork (leaf 4309265) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 119311307448473)) (leaf 693292364427837485998026178568)) (.fork (leaf 457201197817) (leaf 54483429))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 62129856897071)) (leaf 132505178595473)) (.fork (leaf 101716973494325) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 125908377215173)) (leaf 4571547)) (.fork (leaf 4588017) (leaf 26941055115281))) (.fork (.fork (leaf 4440533) (leaf 14844413698051)) (.fork (leaf 141304358985975) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4489633)) (leaf 70926620958785)) (.fork (leaf 4210971) (leaf 4440517))) (.fork (.fork (.fork (leaf 4292893) (leaf 70927023824991)) (leaf 106113677910169)) (.fork (leaf 4538827) (leaf 48933972287557)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 85221748859011)) (leaf 136905372803301)) (.fork (leaf 1143928535577249675705230868558) (leaf 95119232573485))) (.fork (.fork (leaf 4506083) (leaf 38655893521)) (.fork (leaf 35736342732817) (leaf 141303419314385))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 454113813233)) (leaf 45631544647683)) (.fork (leaf 99515801968661) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 4587983) (leaf 106115288703129)) (leaf 4391281)) (.fork (leaf 1059748007188411278803332268172) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 4555263) (leaf 4366867)) (leaf 452368769771)) (.fork (leaf 4424133) (leaf 54628696190))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 681)) (.fork (leaf 4407731) (leaf 4473337))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 85222151577731)) (leaf 1247920940039705215139034103928)) (.fork (leaf 58384665) (leaf 4424073))) (.fork (.fork (.fork (leaf 4522401) (leaf 4440525)) (leaf 136901614280857)) (.fork (leaf 69826572574823) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 53332287299657)) (leaf 51944013910)) (.fork (leaf 61029808365639) (leaf 95110776053773))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 55531042086981)) (leaf 54335955)) (.fork (leaf 69826572574767) (leaf 68725987057749))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1138976170440675999679115264076)) (leaf 58006419)) (.fork (leaf 4391295) (leaf 56498907))) (.fork (.fork (.fork (leaf 51809779796) (leaf 99517815234611)) (leaf 46440415236)) (.fork (leaf 130) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 138005018534011)) (leaf 4596271)) (.fork (leaf 31339638497305) (leaf 4334095))) (.fork (.fork (leaf 35738356211743) (leaf 18144022437911)) (.fork (leaf 4407759) (leaf 16084238292916330507))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 35738356146207)) (leaf 57088803)) (.fork (leaf 53330676293661) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 137997098901595)) (leaf 970605442699177659059233914888)) (.fork (leaf 1030033819615609698666218127392) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 457335431929)) (leaf 96214716899343)) (.fork (leaf 4325729) (leaf 4342033))) (.fork (.fork (leaf 95111044505613) (leaf 136905641074869)) (.fork (leaf 4522421) (leaf 4440541))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4440571)) (leaf 955748349207967563039883952259)) (.fork (leaf 34636696870935) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 85218258296859)) (leaf 41877512257)) (.fork (leaf 665) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 4473303)) (leaf 61029942616163)) (.fork (leaf 4358441) (leaf 476665144109))) (.fork (.fork (leaf 67626206978075) (leaf 698225385127853240133640929290)) (.fork (leaf 66528440279095) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 131403384938543)) (leaf 134705812644067)) (.fork (leaf 4473317) (leaf 4440451))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4506057)) (leaf 4473301)) (.fork (leaf 16079734143533146123) (leaf 140203907735759)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 58219437)) (leaf 673482905652376172523805573128)) (.fork (leaf 911196409186092210184164016208) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 48453926946) (leaf 1124119076506712518494186946630)) (.fork (leaf 732911281978543928618877485064) (leaf 4309289))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 87421577420827)) (leaf 35737953542169)) (.fork (leaf 53795217) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4260113)) (leaf 72018749874179)) (.fork (leaf 105015105871919) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 4440501)) (leaf 42336097181701)) (.fork (leaf 99509359501333) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 17043571204103) (leaf 18143888220177)) (.fork (leaf 4407703) (leaf 57809787))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4522453)) (leaf 56171187)) (.fork (leaf 106115691372719) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 4563499) (leaf 4538845)) (leaf 136903762026697)) (.fork (leaf 4424129) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4522395)) (leaf 111610833232003)) (.fork (leaf 4235779) (leaf 4440469))) (.fork (.fork (leaf 138003407790235) (leaf 4489627)) (.fork (leaf 66526426767385) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 53221707)) (leaf 114912724066449)) (.fork (leaf 1247920940039705221736103870584) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 30239724199943)) (leaf 35737416605713)) (.fork (leaf 635) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 58039191)) (leaf 911196409186092209084383756336)) (.fork (leaf 631) (leaf 4473271))) (.fork (.fork (leaf 120407060602907) (leaf 4243715)) (.fork (leaf 52229017165851) (leaf 841863304062557166928214507588))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e060908b1c96ff212458e4b7d8a5a2c725bdc1e316392de61c08b1c96ef2c6c33f8b1c96eb2c6c19a8b1c96e71f8c58e4b71963a133458d4b6f963a1c5c58d4b6d96360fec58e4b6b963a030c58d4b69963a246458d4b67963a186c58d4b65963a0b7c58d4b63963a253c58d4b61963a09841424b5f963a1c1c14249fb93f62c725aecb1d04ee2c6a5adc40916392d660668b1c96af249458e4b558c4e2c725a9c2eb16392d463cb8b1c969f19540e04b4d8c1212e428686e1047620ac0a787d310ae0f840374b438efa0a42589cb130a320b1a59cc755163a287c50d8b1e933f0cac5348a67133e1c144938531134e2cbc3208b3908f12d2e421862509b22d1456d853907ea2d2c5898adb15ae2d0417c8407058e0cec28c8269025a058c5a14b4b857a0dd41634b438bca2d0a5a2cad70af22d125a4c25b0e022b145648822968f1b4c0798b42968b1d1c5a1ca2906f92d065878a4f02f60f7259fc90d167b14c44a14b3b961a20544ee89db00ae0e644328479124e1d041c18b3990fe0ed24cfcb2d065602cc38286750a6217044a18a89045a268e47189a3133a267c432847900f610a24d1cb0d102a03b43a0807b10ca268c23c4b21961e259c125817b0cc22c5a59bcb33165a2cdc260890d0a621f6c0598b19128608b403d8b2108f22734541827a96431844260890d0a6202cc3ed8b20966f2cb459987db098202cc4e889d7166b09ec53f85c096671844596c1e516631ecc11688e3165e2cc44cf89a316592cc6598829b0d961ecc181822d124e01ec5328478966303b42148815161a26744324b2f93422694596cb0d10ca2cae3a0881496530af41ba83f4964f0fa45458a8512fa00bc2d68b258b82273413d4b23876a11e2590c5c116322a244a18479045a01ea58fc22f00b12c6e4708b1a963b177458dc6e307952c6658c89cd13aa09ec54089269633170453f8a8704f6273c4934b1795f22c561ee8a4d0ded2c4e47f8b11913e2c3e4b38316961b19542a74b0b82fa139a584c8a309cd2c1e2cc84e6960b09342734b038de2139a580c3d709cd2bfe10984e695fb139c46781a895f7139c14381a895f3139c20a81a895ef139c1f9872e95eb139c05d872e95e7139c489872e95e3139c30a872e95df07f42e54aed8722172a575c9590b952ba6422872e95cf00f43974ae585261cba571c7390e5d2b8620f872e95bf038c3974add8d121cba56dc72f0fe2104a56cc72f0e4a104a56bc72f1256104a56ac72f0c5a104a569c72f0f36104a568c4e7037e035a567c4e706b6035a566c4e70032035a565c4e7130e035a564c72f0e660d3a563c72f08320d3a562c72f01ba0d3a561c72f100a0d3a560c8f50b952afe16d85ca957b1e342e54abb88d2172a55cc12f0b952ade42985ca956b14ec2e54ab383da172a558c6a30b952abe1c485ca955b012c2e54aab86ee172a554c5cb006e0a12553c5cb05e20a12552c5cb090a0a12551c5cb04220a12550c5cb0d6e0a1254fc3bd01ad2a7604180d6953723a406b4a998bc6035a54bc68101ad2a5619c80d695271fac06b4a91880a035a547c0d712421ff2546c0d705ce1ff2545c0d708ea1ff2544c0d710be1ff2543c0d70a8e1ff2542c0d703fe1ff2541c0d707261ff2540c0d700a21ff253fc0d712b61ff253ec0d708420d3a53dc0d701ca0d3a53cc0d7101e0d3a53bc6730b9529d619485ca94e71f642e54a71869e12fc06b4a6f869e063c06b4a6d869e22dc06b4a6b869e16ac06b4a69869e21640004a67869e07d40004a65869e0e2c0004a6388aa06a2530c9370351297e31a81a894bb01a40d44a5b91a606a252cc28b0351295e20b81a894ab06a44c984e694a70d1c0d44a51835209f42734a4f835224bc2734a4d83521e842734a4b878a0a12524c08d0509291e4798284948b17c41424a4385560a12520c759050928fe0368412947b23642094a3b851e104a51cc41b082528de06f8412946b201c2094a3389de104a518c19d082528be13c8412945b104c431872e9457104c2a6872e9453104c1e4872e944f06a409887fc944b06a442a87fc944706a429e87fc944306a40f787fc943f25ec1424a1d82d20a1250dc887050928662bf8284942f08d41424a158dae0a12509c3c1050928464768284941f17ac1424a0d854a0a12505c7510509282614280670b95281e14288d10b9528162e6828494070a1414485ca94030a1427585ca93ff0a140d785ca93fb0a1434785ca93f70fac14249f989a21ff24fbc5bb0ff927d613787fc93e71c6c3fe49f187fe1ff24f7c0c70ff927b648e87fc93d718843fe49e98d4a1ff24f3c9530ff927963fe86db01ad278e3fe808b01ad27863fe88f101ad277e2f787fc93bb1ff43ab80d693b71ff407e80d693b31ff428480d693af1ff41b280d693ab1ff400f80d693a71ff44b780d693a31ff418e80d6939f1ff43e680d6939b1ff425980d693971ff423b800093931ff44308000938f1ff42a58000938b0a1417e85ca9387055c14249c190f20a124dfc56d050926f6112828493771b0c14249b9875a0a124dbc00100ee1ff24dac0010bae1ff24d9c165000126c64428000935f1b5400049ad803600024d5c00110760d3a4d4c1d30001269e00087a3069d2696000886d069d268e000855f069d268600083a5069d267e0008065069d267600088cd069d) (q (ReplayFast.packedGroup 6 0x2bf429c8c8507e9327e2058c9f0681346e37e81189a330d840554c8595f632145268d178dee0b1c60d8d1586ea092c15e4d138e1e255c3bd4c6d98da243a688c44f07aa16543e38b149a1f2fec0fd4ce39452338a686c6e101fd342e15f800914a5342640d84d89a0f2b0c56286a699f716f41888cfa9a0b2bb43bd4ce780ba339a681cb1707ea14e44214d019806265267fc4cf036533f6248873499f72b0c5628ac7155233bc2234ce7955a2eac2de850b19ce011a67ccb4509b133de60886ea99eb16243ae821a995332a44214cf390121cec2704cf181460f7458785fc99df30ec3094c918b1210fc335825700de029c4ba86bb0fa620ac4488c91029e147c14683fd016a2aa2676c51f069202d2675c44f0dee1f1c1ea4b178956092c15e867906ea113c16383d50b2a1f1c58b4cd5885e31ec2bc837d15aa3352554c4651552049a63bc4f718ed2c4e58985b09667090c5994b21964209d263dcc7b0bc933a6163877b06ea1c3a673cc4d050132f62558cbc9993332441c4ce5922a260c1634ce395ae2b6c1be8843058e03cc4c186d3122a1a82667cccf12a9338600184670d21337e1488cdd8a4e1b0266dcaf115ea0bd266cc3490a3d335e233800294c319bc53081cc99ab0b1c4218cd386ea32a2668c38f01e1333e2008c71119133363e983e0994f329c35e4ccb893a1d72664c6f70f8e1bba663c0c9198b04fc1a84cc3884e16340f04cc18692188a65fc44f197b16541ee4cbb97f61aaa65cc34911dd32b64218539195a0f7265bc70f0ef532d6078877a99670ad433a4c8595fa32141634cb1893a10fa64ac66b192932be136891e995b16541fa844f0cf132ae35086d299530fd429c4c4f989e2312653c7710a692cbe5d58b2e994b30cc3494ca386c20a9a650c2b50282016c2c74c9f8282016c44b4b1d97de2c7258dc92312b92c761d986c9163a04cc58d4b2193120a8463dc16318f609a4589c03516262c8415e4c91814e1f4c648882a993b19ac37e4c9b87d20cac15a8c8b9916163a64cc66b072a325e2c4843e992b095c0374b1186ea2c440514c93917a1e2a648c589112210fc0a7866b191e095c146806e991f24d45de8632991b1c9c3ce4c8b80b620240a0873b09c2102a644c40b0282016a643c36102cd32161ee8b2990862c3c5948538990703cc4604c81918a31fe37280d10aa6258263ec74709b131ee096884298f3303c2164c778b8624b41048657079a2cca63acc19088a1b944b0855301a2231407386c103ba149c2b584230e760d14270872708161e740a0839d00b605d42c788fb056a00bc33a83e9121a04942988b1910fe2c8c4938943045a31141484c7390561f4a638c4cf035528e64b18a390aa931be5f684c317021552636c77105c9317e1bd8c5e98d70d244284c6988ce04a2623ca75188d319e5d581a498cb08fc631c809036a1cec3f94c5998b226744328429166e111437289610aa6034446280e71011318640c8a01053d317e1a680d500be28f40474c5d975a2b5c19f868305c2246c3c8851b173a29ac5378aaa98b705cc4f6823c98b32c3440a80ed166e111437289610aa6034446280e71011315e612892698ab1b94404896101ce154c46280d098a72e345f482d90aa22e0c3914c518a621c1413d4c4f81ce2022617cc2f1331310e1a88c43034531366208850989722f43844b2f979e1fe2591c9a716462cba624cb8d053a1d541cd4b19865619041c18531121a1c1433a8b18988f18bc0d14c4594ce268a621c8bd037131061a48998987f1dc44874c3d8d1630ee1b083ce987322f41aa4c37899e13d261ac62f0f1130ce3b881d69863188c617c349002130b64cc8c2b869226324cfca6914ce249c4d389d5165e11e44cf83b5163221fc33a8c290c812cfe4e689cf0b82249c33a8b3e985324342984c27965a1304222819e984b250c1164b33833e20c40c88b3298470f741638b0f18430af41ba4c1f98361bda60ec44f0b2a0f7260dc9670cc12c3e587817a96232c4404f4c198fb62cca596c0b316592cc64268b30982f195444a4c15813623e2609c5f7056130463b08440981f040c4164c0d86de00aa605c3270fad302625e818a980f22d42d44c0584b61c02601c3e5015d3006483860a97ff0b343c14bfd88ba047a5fdc37f00812fe649d863a97ef0bfc3d64bf5892605625f9c87b0add2fc611486c697df0ec403c4bed81d6204a5f5c4fb03792fa61ac801497cf261433e4be586661f825f1c8bb0b6d2f86135871497bf131c58d4bdd8b5e2c6a5edc26516352f6632a856497af195410c4bd59636025c2e54ac195822c6a5e9c50f16352f460e58b1a979f0dac58d4bcd804e2c6a5e5c97716352f263368b1a978f0c9458d4bc58faa2c6a5e1c4bb16352f060c38b1a977f0a5c58d4bbd96361cf458e4bbb963613e458e4bb9963606ec58e4bb796360d5c58e4bb59636004c58e4bb3963619ec58e4bb196360cc458e4baf9636132c58e4bad96361bb42e54bab96360f4c2e54ba98caa01d25d3c8dd16352e962e98b1a97470a5458d4ba18caa212a5cfc6550a5d2e7632a846f069d2e6e34e8b1c97330e1458e4b97808a2c725cac94516392e4e3218b1c97230c1c58e4b8f963a00b41424a1f943e2c725c6cb1d0ce20a125c5c90916392e263068b1c970f0b3c58e4b858f0a2c725c1c45f1639) (ReplayFast.packedGroup 6 0x21fc591892699c7356459b8445033d360e54b8d82961f0a7450c882f0735360e59f86c1007e182425c850d012a193c5428d8305f20ba44218b0f057a2304671844f15ae2d1c3508adb1b22361c6c88b3f0d8200fc30484b90a1a02543278a851b060be41748843161e0af469284d912462574370882b0fa6029c0ee88770ad60c8c11d88c119c617f42278adb15fe158417083790c2631141168a6914ce36146748b3f03ba21dc2b58ce3089e0f5453f8c45045a29a45338c1b0f8e165410788cb07ba1864283896d10121cd4051873b1b1e13842058be9017a185c0a0819f00b6326c63a858f024a170415a8d5b133e18a44a1889b08c61c8c07a8b55039a27dc3014ce98dee2934453831b07ba202405187350b2a1cec6c784ab09c211ac465840b17d202f430b8141033e016c64d858f024a0ad46ad899f0c52250c44d846314c203d43914d879b0e12c46744d878dee306c2ca83dd06c633a26c8cb3f0d8200fc30484b90a1a02543278a851b060be41748843161e0af469284d912462574370882b0fa6029c191823b1182338c2278adb15fe158417083790c2636446c28d871b1a2cfc0ee88770ad6338c2278a7f188a08b45348a67149a0f7440485950e7612ac27089331196102c0a0819f00b6326c63a858f024a170415a8d5b0bb6267c6c489430c52118c6294d8d8dee306c6c6859514960f726c8cb3f0d8200fc30484b90a1a02543278a851b060be41748843161e0af469284d912462574370882b0fa6029c191823b1182338c2278ad7168e1a8456d8aff0ac20b841bc8613158e2b0c6c88b3f0d8200fc30484b90a1a02543278a851b060be41748843161e0af469284d912462574370882b06462304671844f07aa2b5c5a386a115b62bfc2b082e10c262f545638ac31b0e1aec5548a7717fe079c5048aa3154a2a9c668859507ba293468286f7058e28443e383750ff61c3c65a877a9b23364437b8a4d1b160f7435d8aa90b2a29dc5ff81e71412334261acac7158630d26c8cadb183636342ca83dd148633a2668c4ab18361fec37b82c706ea1c3c6684d8f95922b0c0a78ba717ba1222668c77b142233426c6c3d515922b0c60d87c70b2a1a541ee8b8f074e2ddc5cc814f174e12226c5cce3089e210c56b8b470d4229fc56d8a6914ce29341ee82c7101216541ba84ab0e1e232c3bd8593033e31d42e085db17d200a26c4c743113600a26c3cb3f0d8200fc30484b90a1a02543278a851b060be41748843161e0af469284d912462574370882b0fa6029c11d88c119c6113c56d8aff0ac20b841bc8a7f15922b0c5348a670c321ed423583dd029e165464784ab1836301c46586f71012067c63a85c10bb62fa44bc4d85958e2b0c35d8a7715da079a6c1ca7f149e0f7459f86c1007e182425c850d012a193c52888090dee360c60d88c10b2a113c6714d83950a2a0c540879505d2257417c86e113b2067c41585c10fa6029c63a4d8198062b24561813517ba1e9a6bfc5d5068932b65288a4f195935f65f7887c965b2cb413d4b2594da29bc2bd4ca7971a0414506820699a705146698ca70611306660984a7146a196a6a3cd47033e11142608c19121a170459889cd0e46185c13d4c27833e2a2c5428445184e30645924d7b871e10b26bcc9e103ed35de5658ad10f1134fe49c8d3e9aeb2e0464f4d73944e288452284df093535c64a185729adf05e452282329adb240435c8a049ad7015c1cc8c169ad3156423e4cb5996a28cc27f4d678f2a25726b2c6e11055358e4fd820a96232c441634c73814e1b846394d6197fa2b1456382b69abf115c5b686029a872fb46a14c3595da30d2682c2c7149a1bdc57f8c1b0ac2092c17082bd03aa0dd4555870f1a0935764e889d7166a041c37289610aa6034446280e71011356e021849702ba2c8c1c1892698972aac3c48c4b08a12d162bc842f0676032c1008171055a00942d288470efa1bf4148866b168a10fc26c85890c4a0e526acc0ed08522054432899d161932b66568d579a52307a6aac6cf072d32f629382229683113c5108a25149e2d0465e85fd0506028c5ca81ac9aa71384644cc890b1d2cd6195890d0e0a19d459a4a3997da27ec51c4d5197da27ec0ed8b890415334e5d685d100e534966928cd31689353e521836301e135362b581dd014e1f4c41586e112ba248c17c8c21968230841634b3d83ba15aa59fcc59033d2c665478a8d15162a141958b19167e21fc13d8b230e0a2cf44934d4b80be2dbc3e04b1595f62c3e1258b0f18362c526a4cbe302361d0c3df4c8181ce32026a3cb2d098211140cf4d459376177c3df4d438f622cba58fca1f17e628345c28437163d35062078bb9118d34e65f98b8d1a7134fe374842c9a7b1ddc2e781169a77303c5768271010e251a629c0bd0e6a28344178c529a73205c5c185509a6f2f9c08b4c31955a2f8c31f847f14ea17e45fc8d2f1862068a69acbe3141e14a40b94d3390ee1cd2698c24b0bf934be5618ac503f134b60ba88fa9a572abc5f98ac1131a214426e874b128d32661a487f696870be4590820102e20ab401285a5108e2d0c37e8b4b193134a657c8b2987ba2ca41634d27872e1b3c1764c6b98d61fda692cadb058d348e5f98ac10942021c13884dd128e3486634800a9a3f111460c85c09a3b008c2e8895499ab28a466a4c859086))) (q (q (ReplayFast.packedGroup 6 0x119c2c34ec588ce00e2761c46707cd3b0623383ec9d7f0d240628b9c9d7b0d240104ebb869202c24efc0cf0f76277a6bcc0cf05c635e275cc0cf12513ade067820294a723dc4008a52940b23dc4388a049b3723dc2458d9a9d6b23dc1184eb391ee24f2758c8f70c553abe47b82ee977f13b41138bbe9d5b13b43b78aaa952313b426b8a909d5713b40ca8b9c9d5313b43b64ea789da0612752c4ed04b93a8e27688b29d4313b44a54e9f86c21c845484e9d86c2063274dc36107bd3a66300823713bd3a5e300830b0f713a56300832c9d27180442e4e918c020ea2747c6010e513a3630084949d1718042824e898ac60d4c5294b738ac6005c5b94e878ac616044ef49a98ac617fc4d44e858ac6085c6cd4e838ac6216c6bc4e818ac620745a74e7f8ac61cc273ec5630c8939ee2b1813a9cf3158c46d4e778e46097c1694e758e460fa42314e738e4624345984d59924e18a41c1815c9ae3249c3148d711ab139c63b8886f15fd39be3b8800f15b939b63b888df177d39ae3b8851b155539a63b882731521399e3b8861f173939963b887ae9cc71dc40cb4e618ee218da6d6c24f1b59397e4cd8dac9cbb1ea46cd4e5b8296366a72cc6951b35395e06d8a529cab08545024e53890628126dac35d1b69394609b8d789c9f11c46bc4e4d8f2635e2725c5411af139262ae8d789c8f01243dc4e4587461ee2721c749169d39060318b4e9c7f052457f4e3d85e62bfa71dc48715fd38e64068adc9c6f17645df4e35875e2efa719c83d155538c60cc8a909c5f16fc5484e2d917e2a42715c5b9173938a63ef89149c4f1f4c0534e2588460d12711c3e902492cce4b08b32961b125c5864cfb90fe2c361da8b0c99cf2fb46734d2b981e34aa6cacbed1b2934765fc8d1c9a7b2f9c69e4d4597c6351262dcbe318b534ee5598d3a9a9f303c6a74bfd97fa33ea602cc050a39300e60180049c43303c4a34e1f981e1a7a70ecc0f0c8d386e60783869c3330540f84e1797fa0ada70acbfd088d384e5fe87669c232ff44194e0f97ce240a706cbe90ced382e603857c97df2fbc08e4e0997c61efa703cbe9099138165f480329c072fbc2954e0197ce1dda6ffcc13094d37f6609872a9bf7300c3d34df998060bd26fbcbe7012537d660288229be7301407c4df1980a07126f7cbf9071937b65fc89549bd72fe40fc4de997f2013a6f3cbf90a85379660989649bc72fbc0ad4de19826171a6efcc1301a537765f489809bb72fa43ee4dd997d20cba6ebcbe7022d37565f382c29ba7300c0d64dd198260c4a6e7cc130cb537365fc808e9b972fe41e34dc997f208e26e3cbfd07e1371660780f09b87303c27f4dc197c608f26dfcbf90b0936f65fc86de9b77303c3a24db994561fba6dbcbe3112536d64f187e49b672f8c24f4db197c6162a6d7cbe302e536b652a87749b572ff405c4da997fa1c326d3cbad00e536965fc86a69b47303c0234da197c6068a6cfca5512d532865c68ca09b3b2b346058702994f2fcc6534d79943e35e25a0cc031681358e5f68d629a0f2fe46834d2f97f234ba597cbed165d336e6018cda96732fcc59c4c8f9806323a6a0cc131a812ea653c8ba8969f2d7c5a74d9b971e0e9a6a5cc131a95357e5f38d5e9b33300c3ff8b7109d131866078c609aa3282c2618d509a872adc6a14d859b0a0e626cbcc0f061136564fd8b8712c5364e0a788911055362e233859099432fcc02c82410aa12c66606875a9b032e946c04b35964614c459a82b5033d2c9e5f787809b232fbc22c4d8d9b1a0d14393879d073a05d40cf88fb164614c45458a8513a2275c13d8d910b812cae64086c110120774293856b16562c9c39d822d024a138458c840b1942067a6a9caed109d30ae61587f6964f2024593873b1aa61d9265ac3490dfd34161b4825699a320bc5068d3898a7123c41586ad0dc12a9e07780f5022d2a8e5ce83610f21334e5fe81089aef2af40a287d1181e17445778a2b1aee021c6698bb91a4535de5778abd138a2b046bb8aa3181e2b5c5538aef157a27145608d7715462eb45158c530692087c0398bdf018a303c56a808109aa2bfc43787710a6a011c2de8aef175a2b5c3d28561027e0d8419b893f03aa2aac5378b9d0e3a2a042b88788954f213c5538a7117f621bc3d28771027e14d419b80470b7a1c72553cad515fd2a8e56a861306c2158457f4d77938a303c5778bad15962b446bb8c4b121e1dc429a8663008d314e5778ad5016a05246bb8afe9ab30a6c6ac4d2d8e4e1e741ce8d2c9b13009460dc2ad162b05c466ac20116432c84065833b19aa0af458a842f183615e26c6cb450baa202263bcc771011267e19d8406990320246408c269ab7193c63ac095193714346c7c4b91687182466e4b4582aa26ae4d58b45195a2d0a60dccad05f126ae6428b4499bb00fc3608b3e98b33164360852714d20a4259bcb37033d316662c819e965731141484c25984a33745954c2594ce0a4259bcd59088a2cda595cc59033d2c365958b0c9abb33a46ae853099d333a461289ab134533a64d389271b0b361467480d7111a0d3a674cce90ffa1f3c06b4ce9800222ac1a74d859b0a33a400085a1069d33a63fe831f01ad361606b816f069d34965f782b310f9361e5058bed13f622e45bd85549b2300bc3824b47982609fa591cc45045a29a453386411286) (ReplayFast.packedGroup 6 0x3b347e488351b053f265e68df3168e2c146c14fc7942e0f6c6e14fc5967e359c6ad8d651ec92b5e26f8e4099072b5c6414fc3945231f27e0ce0f1d9e1e627dfc2491de93ef6577806b1dd537ce5648ac51be53eee5448a871ccd276e7a5897d13b627644e98f331dc22a245438a7f1346363c62b4fb9995a15e27dbca1714363e8464f4fb580ae36147554c038c32141c72c49c797a23bd24e5c9cb138e300a7d9c97f1bc53ec62508efa9f5f2a0c5408b9c9e6739d47998b309f5b227477a4fab8af232a458b87fb15d62c4c69fca111a7d3ea656a8f9e9f4f274c4ec8cb316593e965ba8bcb178a3e845a28a0d1f470dc47804fa1935633ca635cddf18d6365a7cfc625145231ec63e8c850af13e7616a8c1e9f372acc2de8da29f3316f47104f978f96071c6ab4f95999a35943128b1b072a2cac64b8c9499bb32cc5964b4d969a33727c9cce519553e466c98ccc9f1f176c1b64f8d9706375a7c5cb811e053e260c98f029f0f27547048e0f1372066c67d4f8585a22e7a7c1cc7718a13e067708c509efb31dc7be4f7f9a3e346c4e68b2c9efb2cc47bb8e729ef7388c4be8ee1139a267a7bcc9a1134a3bc27bbc9cd1965356e6b38d5b1aca389c5954f7590823c9a7b9c9570c7236ea7b8c5b51b353dbe5cd8f269edb27045ad8e409ed71c4c4e183ba9ed30d8c72c4d11895634427b3cc4f18fd3d967138f5c990732ac6414f63926612ac75c8c1d1a6200745c88e5c999328a463e4c839452320a714cc9d16463d2c4be89d31b1e29fc7aa4f379e6e29445278e2919ca2be46644d3f92ae34fa7b0ca211446073434c85109ebf276468f89d314fe346c5964f5d83ba337c2b58f5b99163cea7accc23196d3d5e4e98b2d1e9627647708c5116463274659856b19153d567a589d91dc239cc73a8cb316463d4e6448c9d1e913d465278cf09ae310dc3aa8b11196d3d1e4d58cf3191227644e98c291e733ce46594f4f9e96276c4ec89d31e9e3d1c4ed89d3150e29fc0f585371ae226ac7a28c509e8f185c1338ee118a229927a7cf4b13b2274c7a78f4b12fa276c4e98a8714fe04ac6c78d709e9f3d347398d7f13b627645408f4f191233cc4d580bd1a5a3d1c6b84f4f93b232ca532cd7114ca18a4320815c94cb29944d14f4d9dc22cc27a5cd7f1a593d262b58cf29e8f3b8473a4f45991631da7a1cbc91df13d060b08a0311053cfe40f8e149e7b179c1f78d4a9e7727644e98b349e7331dc53f8c50982f27744ed8d85040a305a79bca4f095632fa79acf3513b627644e98c7719662a245438a7f1346314462b4f3593b6274c6148b2d1e672a0c5408f3198ae268a667cbf91756333a62fcbf918bd2c3602b847910ca249c314825f0f0e1a5c5864b0f97e62c3a60bc057182d34e62ba8be3143234e469387be9e5f303c6734cfb80ae11e44328927070633ea796c05708f22194314804316193cae5c68bf306e2154269fcc0f148a34fa691cc0f1566348a6dccaf706c20fdc05f4b6196c2158c3428db89e532bdc3b88711017d3c9e5b081a71b713c965b181f30c913c8e57b85b3017d35ce37489c11ae5310e55b8bed17a229d45d58be30c7e11fc4138c43050131be4fd8a1318dd3c8653d8be505913c7e53d8be50c0d33de5798cf69e3b2fdc56282529e3727ec5f6839e9e3327ec5f686b29e2f27ec5f689629893286c5f98c489e2b2fd40704f1397ea13c2788cbf5101532ee5138cba9a1f289c6874f0f98122b2c2b84f0d97ca27244014f0b971a2fcc3584f09971a2fcc02c4f07971a2fcc1cd4f0593f62fb44b14f0393f62fb42aa4f01971a2fcc1034eff971a2fcc2a84efd958a2fdc2cf4efb97e62b0426e4ef997562fb43fc4c6797da319a77bcbed17560a0277acbed17561392623cabf17c6311a779cc09159608aa5fdcac717f62b4438e4c019802272c4984ba996ba0d241108ba89de3015c23c88650c8233ea777cb5d0ee21afc5d44bd997ea2b0c5ec4bd797ea2b0c5eb4eed9412222c36e4da7945604fc43a8da69dd728ac23385691b4d3ba65158349043e369a773ca2b0ee21af46d34ee594560eac6d34ee39456054c6d34b45901206d45a285d50d1935fe4048b451afd32361a08c8d073a128a599c341166603442a94cb3833e32cc2e04d1f9a3e067a696cd2d033d31de0cf82b50655346e0cf84450981363e13d87230b5a118a598c27b0e461c14598499f84f616b40924d159a2a0b1a63dc37d05f231ec4cf4c7d98fa0df2641cc8306f931d617c848f18ea248c0294ccb85f210bc4cf4b1b96360be26adcd5b05d20be266ac14f043633546654c9b993608ec0a74cb1829e33546584b15962a17cc10d4d0d843634346c74c1b85221aec60d83691a353626148806f1b1222bc08c4cbd85221cd465e8c76993b0a4464e81189dc300bc2e04cc999920f72698cd3101452c865908549091d3b7e356848e9a0b1aec0378c1b1a0933f635d8975014d2d0e5a183230d7533360378ccd19b92c4e421877b162614e2655ccab108526ae4d58cfc9dbb1b3c4a487b8969f1b3c2188b4e9db71b3c1dc4ed98d9e1e7a76bc55904193b562ac894c9da715642e24ed18ab201c2767c55904a1367e09f80f71b3d2bfe09f87a515fd2b7609f84f315b92aae09f845115553b3609f89969d97119c0db8adc9d93119c0888aaa973b119c38c8b9c9d8f)) (q (ReplayFast.packedGroup 6 0x18941ca8c971eae2c6c6bf8d2d159a2b6c7e28c8319ca301c5918ac91586404c07a8969010a364c76f8cf11d4f323c22983791d4e328c6f98b4905763c7a6bace2503ba389c6b28cf91fa618941ca8c971eae2c6c6bf8d2d20362b6c7e28c8319ca301c5918ac9158e402c4d58267202603d44758b511f2a403467e847f1921402e4998afb1fea402a807cafb203a3452712ccf91fa615ac80d8d651c4e389458b900f1eb633cc6444e258ad638946968cf91fa6301c5918a691592299c5618b2b1aea04ac133901301ea3f446478a9108a535d62b58b3f1a6633e45918d75153207ac54f8ff31e8935d65958cf9167e3d7458d8d6515b63f146418ce51fa6301c6718ac514d22b245338ac31c5a3a7c65781d106f2383464781231fa2140c4108f951ffe37ac606847f081a2d0c65b8a0d0eaa29146e187fb0aee12ac75c8d3119e63c244138d74a03b40546114f5b96464064614500f967e406c6b28e271eba2cac0f58cf31fbe403a80dd01b15163d6c58d501b964630a46798c89203332cc4e68f82a02f33c46989015949a307a809c97d1b1e39d44e68ee0a023282c6ca500f963635946038b2315922b1c5618e7518a203d44758b511fa23e54647883f1d8240345a1847f155140364e189171c91402e8058a0d1e0d402e7fa8933141a04147848c1f16de2db460e9009818239245018e58a00f28344178f069feb141c18d8feb983e30727f6c755189227e40144ff9948a370a7a2cf451ce93fce59f8f5d1656301c5648ac301ea25a47e88c751ae3323c802cb4919460de27e9cfc519062b6c54289e114fe2a5c7e9900505b235c46448fa11fc6232c7f98c89141a40027f9ccf919ca3fcc5a58395192e301c7e28c8315b62b145648ac31c4e359458d8a23144230847aa802901ea23ac04287551fa232547a88cb7191e10341b38ff9107d3fce0ee856b19e540167e98a85152a2a5c4f08b3f164640146bf8d2d14fe31dc6448fa11dc227647f450059c463f748028ff314fe2a147f64ff399f23fcc4de8ff51fd53fce56d8fc51906339450c8a851fd632247f186b512663fcc4528db0a00b34cc7d08f4703ba32247138b351aca2c6c67c8ca9162e1ad45078ff69ff332bc6f34d2f9c4e325c6038adb15922b0c6608cd9191e364c2818821192a3ff45885001950a32b4679856b03ba389c6b28b1b1fce3f8c4998d7f1a5a29fc5918f09170639d47f48ee09ae32c8c63b8b351cea3cec5a58395192e301c59f80f511d602146b89003192a07745068d329ae33f146418b3f19c62b6c5648ac31ae22cfc6548b17126640046548b171266051c5a58395192e338c5628ac91586389c64a8d93191e20fc6578d2f08c218fc6f38c0d1b2a327c6688fa09a5f389c6548b170ff6325c5628ac31a5e37bc23f840d074230347fc8cfca00307746688d329ae333e458d8fd11f2a33946b28c8f1c4e20fc0ee8caf0ad634cc6798b831ff63ffc6068d95193e209c2858d311ae212ac4998f08a0072d2c1ca8b3f15b62b24561900319f232a458890011ffe0b946198c8f1b26389c0ee8a0d1a65400e79d8b3f1636359471381dd141a34ca800cce3104e0d9c7db8b129fff2b145618def08c2379a7fecac5158618fc4138dee9ff7051c6b48fef0f323c227fccb1319ea29143548c789fef046c6d84ff5943232247f186b51b813fc66638ef69fe732246bf8b4b072a325c7e28c83167e2b6c5638ac31dfe3c1c5ba8b8516f22e043aa8507191a33c45568ff31aca2c6c6108f5d168a32dc7f88cfc9fe7389c0ee856b19e53fc657681c903ce3efc66287089fc73f146418f371fc53fae56d8fc51906339450c89e1166a3fac08d882f1fde3c1c1768d551b613fbe2558507197d3fb66548b1712661ad46568a19164630a47f58cb3191233cc2b581dd1c4e359458d8fe71e0e22946d84feb8d6a286408d8db09fcf33e46548adb1fcd3fa67f18933141a2a1456d882f19e63c1c2b581dd1c4e359458d8cf919523f9e283831b1aae34527f2c97d1afe34b27f1ca85162e32a46798cf90ad63f8658d8c7398e607727efcc8918ed3f2653f8b23185232cc6798c8898db31b46f34fdd94d23114796cd59134226944d38f2c9fb731dc6798c889fa72a5c30b80bd1fa63f6c6548b170d6a2a145a589e1180e2b6c5348ac9158631144b4808516223f746478bdd1f923b7c6b28e2703ba15ac6798c8918ee2cd471189d51f9a35627eecca901ea2c5c35a8a8516960e544f08a69188a364c71381dd0ad633cc6448c77166a388c4ea8fcd1ab130ae5578bcd106a17a45a38c2b1f613f3e7e78c8e9fb72c8c73a8d7f1a5a29fc770897d1cee311453489d51ab23f566548b170d6a3f544ff811b1b613f666578ec3158a2b0c6978fd79bce0b445d04fd599522c5c35a8fca9fa72a145a58395192e29fc5918cf91fa62b6c7e28c8319ca2a145a58395192e29fc6038b3f15922b0c6478fd51eba3d547138969010a35947a88fcf1dbd3f566038ac31592323c4f08a8516462c6c6b28e2703ba15ac6798c8918ee2cd47118e7512d2021463a8fcf188a27545348d5915b63f146418ce51a6212ac35a8fcc9fa73f4407a8f551cea2c6c63b8d651912389c59ecb3d19e53f465a58395167e326c6c98f659eca2c6a7e7cbdd1f913f36507811b1b613f2e507811b1b6d3f261bc8ca3022a) (ReplayFast.packedGroup 6 0x40fc6bf8f4b139a3fcc7118c771dc232245458cf3169615ac1ca81dd192e389c6b28fd31fe63d2c4e68e231dc22a2c4e98e271aca2c6c67c8ca916960e5454f8a9912fa301c56d88eb0a060c642f38e771b263b7c58890051b013f4e64a8fd31c4a3fcc7a589cd1c463b8454589d3163633e45a58a9f153231dc4be8d8d17e6301c7f38db31c0e39dc41b8969197234ba81fc9d315b63f146418ce51fba28644dd901f0d6a1944357895f1d623fbc7848f0716da3a0c06081051a15294e75889d316a22e0c7418f09194229645294db399522b6c7e28c8319ca322481989331b662ce47848b13140e284c6468bcf128240fa6d9cadb16ea2e145c08b11191a209c55689411b653e5e7cb8f089e973f4c5918f8319123d2c7e98d8d1c4a3fcc56d8fc5190633945918f83191240cc35a893312fa267c7ee8e27167635927a5c1dd0ad633ca7eaccad190a2c6a59dca1912fa267c5918c511b623fdc6e08ee113722a2c45285291e0e2cec7f38b1a9fe735fc6964d8d9b1a3fcc644903983ba15ac6794d8d95b63f146418fd319ca3fcc64490331196301c5918e271aca36347f98c891f42389456d8fc51906339464490331c4e40e47ee86b51faa283c80f4fd59c4a3f4c71390391fba33e46428ca91646314481e8fd49b1b189480d8d8d072a26ac51189d314423d2c64b897d1eae2a7454c8a9f0a6e363c4b4808500523b7c7a88c1516922f3436c8cff155e3bea6c6ce271aca2b6c7e28c831fa638946728ff3191240cc35a8b2316362a2c6c68d7f1a5a25f481a8d7f1a5a2b6c7e28c831c4a339464490330d6a27347708e231fba283c80f503598a2267c7708fdd13aa40d410289b91f9540fe2858db29fab35fc6968fd51dc140f66bf8d2d12fa2d2c1ca8d65180e2c8c56d8a99153e14dc6c780f512d202146c98edf16222d245ee85ed15b630ac738503b8b7a385281ccfd319f235fc696897d190a2d2c1ca8ca91aca301c56d8e23133e27347708a99153e14dc73b80f512d202146c98edf16222d245ee8c2b1ce217b281bc363104a33c281acc8920661ad40ef8db09b672b145618ff11bdd36c66d889ff1b6540ce7e28c83162e3cdc6548cf319f215ac0ee8e271aca2c6c818cafb1a213fce56d8fc519063f4c7128ce5180e2cfc5918f3b18ee3e0c7ad8e2315162a7454c8a9f1fba26ec7f98fd31c4a31dc7118fdd16463e0c35a8a0f203d3fce2558b17195233e458d8d651c4e077469985371cea2d444b480851fe631d46988c0916922f3474186d912be33fc80f8a07143a3bec1868cb6a03f26ec6e04e259c4a32a456d901f184540be5228c78a05b2834651c1051e0d35d66548adb1a2a34a460f8b1712662e0c5068ca0a03f38946548b17190a3f4c7fc901f16960e5464b8b17180e2cfc5918ac7158635d46448f831eb640ac68b8a99153e04ac69981dd1c4e33f46b28a750c5e2bb4427861312d2328c697501f96261fec50889571a9d40266bf8d2d16960e546038b2315b629a45338cf31f4215ac095826703ba38c48098e271d9a359407a8969010a364c76f8b1117ba20d45e685e9168d34be5a48ede9aeb35fc6968b4b072a325c6038b2315b629a45338cf31f4215ac095826703ba38b48098caf11d6021464a8d7516213fe65068ca91afe34b44be8b1712662c8c7fc8c090a0e3c247838b6f16da2e0c72c8a031c9231446c7882f03d63b827fccca9162e24cc6428ff91afe34b44be8b1712662d2c1ca8b2314d2299c2838f0916de2db45c08b83205632346978e2f03d640246c74ff983ba15ac6798c8920562e0c2838f089a2f16d48134ffd97a207246354f45955233f2815cb2318ee3d6c0f58e749c4b33e43128395192e3f4c7128acb205638946048acb1fa62cfc5918a9903d62a7c0958f4519f218941ca8c9715b63f146418ce5180e2cfc80d8b1b0ad626ac5118c211eba38a479b88eb12d202144658c951dbe3d440148b490eaa02246b88cb69e8b359471381dd0ad634cc7a28e2703ba15ac59f8f5d15b63f146418ce519f2301c6718b8301ea23ac4b480851fa23e5463a8b49011217b41e18caf18663b347ff8c0d1ffa389c0ee856b15b63f146418ce519c624cc3fd8d1716223fe431f901f0a0e33c27fccfc519062b145618fff1bd6303423f840d168632dc50687551ff13ff62558d3119e63ff468b8c9f05da284c76c8d94a0573d5c7ad8b1b1912359471381dd0ad633ca814c3f917323962813cb5113863922812ca4b1cb1408e5c38147141628e2810cb5304093a9e5b68e489a2f3ffc6718ac915862f747fe83671bf62edc80f8fc519062b6c60a875506362d1c65b88351a2d407e7848a1319e6327a6b8ccaf1aeb0d9c7ff4e2599f218941ca8c97180e2b245618e2503ba389c6b28d7515162a640f58a9f163638a407a89691fa235c476f4d759c4a07747138d6519f218941ca8c9715b63f146418ce51fa63d5c58d8afb1a2238940ee8e271aca33e47e98625072a325c7ab8b1b1afe34b457d8acd20362b6c7e28c8319ca301c5918ac9158635d46288ee1203e38940ee8e271aca33e47e98625072a325c7ab8b1b1afe34b45918d7518a23b844998adb15f63d6c6448fc5190633945268df304ce3e847fa9006a03f307c80f89ab04ce404c07a8969010a364c76f8ea71a61407e4998afb1fea401a6f9cd6519f2)))) (q (q (q (ReplayFast.packedGroup 6 0x3e54312839515b63f146418b2319ca2ffc6038ff312fa2b245638ac320362c6c4d58a8b15962bec595900f04ce389c6c78df301ea02145268d931922307c64785931a62045465b8bcd061a2f7476683671bbd3f466b28e2703ba15ac6794c9b82563d5a7f2cb231f06322456d8c85195234548048c1f149a308a6bacff312fa35c44cf8e2916463e0c6448e251f8a320c56d8ce5206624cc6ba8cf90c4a0e5464b8fe51eae07ac6c78b83031228347844fe59fca35d467c8b1b1aca389c0ee856b1ae22c8c7c18cf319113f965918d711f06322456d8fc51906339481989331fe631447128a8b1dc206248034caf8c2630ec7094d759fe625f46b8899f1c522c8c7c18c891c4a2ffc6038ac514d2299c5618c8519e63fe45a5856b1aea0e540ee8d8f192e048c0f58e2d195e37ac4478c949ae32a1459f8b231ae233e47f28d7119f22b6c7e28c8319ca2a5c53f8a851c4a326c16c888f03123f445a58395192e3f146418f371eaa24cc5c18a0d1e113f4658d8f951aca389c0ee856b1fa233cc6444fe59fca38a405e8d331e8e3f82801cb831ce93f460c48e2703ba15ac7e88b17126633cc64490029fa32ffc6038fc519062c8c5648ac318ee400c73a893301ea02142558fd11a62323c41f8ec1195e3f4c7ff859306ce32da676cced191d35c65428b4b072a325c54b8e2517fe301c59f8b2315b62b245638ac3195235c453f8e2519360b6481c4d719fca38a416c80bd1a663e840ee8c891c4e31dc73a888f01ea021464a8c911b262c442c98c8f162635c441f5039831232a458b89331fe62c8c81c8b1712662e0c5068f08a07339d48038ee0a0072fcc6038b2318ee39d45c180f5010a400c7844fe59c4631dc6448c0715b62a1453f8a971fca35fc7d08d2d0c2e3b8473b89d919e615ac0ee8e271aca2c6c67c8ca901ea25a40428fcf162138a65918e2519363f747148f83191240e481e8cf90c4a0e5464b8ff312fa38a45ff8c071646389c6b2901b13561f0c44d88fd0cba325467a8cd916363d5c54c8a9f0a6e363c7ec8969011234ba66ccfc519062b6c5628ac715962b348078f45196e184c2de8c3b1c2d40f65918e291f0632245ff8c0714d2299c6428ca919e62d2c7d0856b072a077464b8e270f86226c32e8c95162633347ec903d1c5933365a58395192e33f45768adb14d2299c29b8bcb1c62348c57f4e299c522a5c59f8b23199a32a45428b4b072a325c54b8bff180e2b6c5628ac91586389c44d8f45016a330466c8c8f1b261f0c32e8821192a2c4c6cf8b10999b07742b58d3319e6185c6448c771cea226c6548bff180e2b6c5628ac30f86197407a8969010a2c4c5888fcf199a3f4c1b38c6c9c532a5c5428bff180e2cfc5628ac319f238a467c8d7f1a5a2a145a58395152e29fc5ff8c0716462b245638e271aca2c6c4ec8f471dc2185c73a87c311362c3a714c1dd1eba34cc58d86171aca1f0c44d8f951fa63f5e1318fd701692c3e07a8c909b2b33046f34fcf950a2d2c1ca8ac9158635946c98fcf1dbd367e1b38de699373fcc4be8c9b1c46267c63b8a7f19123b844ec8fe899372c8c64d8f831b3e365456d8fc5190633945918c9b1f0632248198c51161e35fc6ca8cf90c4a0e5464b8e251fba226c67e8adb1c4e35945458b1b1842326c80d856b1f8a320c6728b231f063224819893314321f0c47e865d0312325467a8cb71e122bb45ba8b811706323471489411e5d2c3e7138d6519f218941ca8c9712663fcc56d8fc5190633947708f5716362bec7fa90069b3f07742b58cf31911365664d8fdd1b2a32145918f83191233cc2b581dd1c4e2d2c1ca8adb195234547e28c8319ca40cc4998a191c4a2ffc5628ac7153a2a7c54d88fd0cba062467a8b131e0e3c2470985bd020a0dc45c28899183e2d14588874f021a367a7ebcea519823f5c6f54d95990a2fcc5348a671d3e07446ec4c9b967e326c7138d65150a2d2c1ca8c97152e35fc7ee8a1915b63f146418ce51c4a2ffc6038ac515922b0c6ca8e27150a2d2c1ca8c97152e3f7450c8b8d1c4a2ffc6038adb15922b1c5618cf919522c5c49987c3113623f432e8189192a33f46488cf516263c245878ab3155220845fe8b7517022cd41318d8d1621365658d8f3b1e6e3224107893319e615ac6ca8fc519062a147138d6516363cdc4998f3b19122b6c6108b4b072a325c54b8d7f143238945ff8c0715922b1c56187c3113623f432e8189192a33f46488cf5196e3c247d28ab3155220845fe8b8104c636347a84d959c522e0c7848c151b2a32547ec883f0112323c7e882a316aa1f247a88e0f1dbe2f946f882bb1e562d1264dc1dd1eba15ac64d8e2519f232a46798b17191224cc7fe8b34993733cc6448a851636359454b8fdd143238945ff8c07164629a45648ac7158631dc59a8cf313ae326c7ee889b1c49326e5a1811b105e2aa405a8cc119b2323c64d8f87143238945ff8c0719c62b1456187c303123e547838deb1bce0bb44a08c0d1db23d2a7c3ce75170633445aa82ed0f3235547678f869fa72b1c5618aa916853d2e64f8b811e093ff60c490069e8b2b1c5618f449b2b3f146418e271aca2c6c79b81471e762b6c6108b4b072a325c5ff8c0708760c54123874d077e365465b8cfd1fa23d446468ab315da2f747fe4d8d8a02323463883671de938967128d8d1e96) (ReplayFast.packedGroup 6 0x267c64481d11fba33cc7d08ddd0ad607746188bff199930c667c8ff31dc232a458b86b5141e3fda683c50b1fe33fc468349ff99e63e842b581dd149b325c67e8f450e12324c69d8d82961f2acc5078c97162e051c59f8ce315b634cc7d081dd1c4e325467e8f4519ea2bb438485bd1926368c60683670a162c4464f8b891e0937ce67c8fdd1c4631dc6448cf30ad607747138d6513ae27546548b17041e32145a58ff312fa2b6c5348d5f03361fb45868edf16a6192c7124fd599f232a458b88cb15b627dc0e6897914b2308a564c9f7204f2dc46ea4e259c4a375a648cb5313822b5a4e4c19b1abd26d6507820f0d6a29a46d88dc11abe26d429489b9139233ea7e6cfcd166938965c58b10997336c44f98d5e99cf07247df4db39abe381e4dc8b3b83360812804ccf9190a2d2c1ca8c9719522c5c465893315b634546b88ac5158e2fcc8048a7f153e2a6c7f38b3b205a19bc1b68ea717fe13147ee8e231fbe31dc2b581dd1c4e33d470981770dce3aa461f8c331cca381c6d98f45163e2c446c08f0e96773f9c8048a7f19f232145a58395192e32a458b89331afe3fcc4be8b231f06267c6448fdd19e628642b58f0903ba2dd45c08b831c4e32346c78b3b0f86226c47e865d192a33f467a8ce716252cee67c8b231f063224679856b03ba389c6b28ff319522c5c49986b5167536ce7138fe719f232145a58395192e35fc6548b17201a0f445ac8c951b26215c6d9502d818234a48168c1e99cf25045768ce6a0132fcc67c8c8514d2299c80489e11d3e07446ec500997e633e46428a6914ce40247f38cf919522c5c4998ff3197238945ff8fe719f232a458b89331afe2b6c68a8a190cba32447848f0716262c445ba8b791702401c0828ab3166a307c6448c8d0e9e09c45a281c9204d38967ee8e23200e3b82804ce9f03a23762813ce1d189a3efa65cccf9195a3fcc65c8fdd1c4631dc7708fe9191132e67f38cf919522c5c49986b514323c1c4528db099232e146508f09183e00746944d71967e35c44e98c911972409c6398adb1f8a320c6728d7113c23d6c64490332012409c3128395197232446b889e113a638945ff8c071fe62c8c5648ac71c4e359480d8b1b1faa26ac56582671be6223c8098d17161d40260ee856b19e531ce545812b18e5409e65c8c911ae2278456d8cf9190a32a468a90271912402460f8a4d1845409e7128d7113c2324465c8cf9015a06244478c8516960e5464b8ca9162e051c4e889cf180e2cfc6718adb1eb640ac0958b51204e34cc7d08e491846077450189ff137e325467e8e59040a30c45b78f89193d32e66b889d31c4a32e454c8c89193632244e689cf13a63fcc5348c451dc2388c6ac8cd903ba15ac6794a99997232446b889e113a638945ff8c07167e2c8c63b8f5b15162a6454f8b1b1aca389c0ee8d330a6e39d444789691f2a31d47ec80891691326e5458fe5963635d66798d651aea15aa66cc625072a325c5ff8e271aca2c6c44d88fd0cba336467a4c73963631cc6994d759c4e077265ccc911ae227844e689cf1c4a2ffc6038ff312fa2b6c5348ac91586311467c8c8519522d2c58b8395192e223c0568cb9191233cc7d0856b03ba389c64a8d651ff22a6454f85371fb220fc0448b491dbe199445089691622364c73b8bdd1ab237ec4dd8b5d1c913fe66428bff1fe629a45338c451dc238b47118fd91ab2333644d865d199a2c4a65cce25015a32a458b86b51ae227444e78a69188a31dc7118d59137639245ab8a0f040a14a47044c91992207742b58cb919e6322265cccb9141a35c44e98ff919222cac58d8d65168607742b58e25111e3e546ba8adb1f8a320c67289e1180e338c7ad902b18622e0c6798c9f1ff628e265ccc911ae2274c7fc8b2b163638940c48d7515b63f146418ce513c22ffc2898d0d197232248198933201a2db45068f089973301c5628ac71eb640ac54c8a9f153625a47098c75048a32e45a44c919ae2274c7fc8e25111e3e540c48625072a325c6ba8adb1f8a320c67289e117fe301c7f98b23158a2b245638ac31c4e359458d8a8b15962bec688893319222db45068f08992340347a28c91016a03d46609013024637aa7fccd751ae227847128adb19f232a47fc8b171a2a34a44998c1f031202b47f28b6d194d3f9672489ff194535d656d8fc5190633946b889e1139e274c7128bff180e2b145348ac7158631146ba8fe503ba2cac2b58b1b1fbe356464d8f95031202b447e865d1d4e34342558b17206632dc64485bd1eb62a6454f8e17048a330465c8de716920d9c63a86651a61326e4478e249fbf388c6798fde9fa3324c7104fe595b63f146418ce5139a273c4e98ff314d231147138d6516362a2c57d8ee11a22388c6ac8189015a3a9a7a5cce3158a2b0c6f58de7128230347a54d759ae2389467c8c8519522d2c58b8395192e223c0c480ad1d4e3f747118c77191233cc2b58d751ae233e46548b171c4a06240568ea71fba388c63b8d7f17e627845ff8c071b66381c7ec810e9aeb32540ee4ea7926628644dd8ea71e113f5e5628ac31fad38a66548b170d6a32145a5839517fe2b145638315057238245898cf517c240ea6b8cff312fa2c8c6b8899f1c5235d47f28cf90c4a0e5464b8fd119363d1a7e8ce251ae23fcc4be899f1c522c8c7c18c891aea3f444478fe519f2)) (q (ReplayFast.packedGroup 6 0x7747a282631d52376a6bacf571bb2336428b8b2b1cd134e65918c77166a39d44ea89d7023620bc66887991a723b3c6d94ff9982a3fe27cccaed1f3136764a88d9c9ff316f45598aed1c413f66804901b1f8a320c56d8fd919ca2c8c53f8f83191240cc4658a8b1ae23d8458d8d651c4e07742b58cf29fb340247038fdd141e3fcc7e28c8316462b6c7ec900920362a148048d711ff23f8c4658f61163635d27eccf8318a232247708ce520661ad47fb4ff99c0e3f745078fc519062b6c6448b351ff233947f7900705da35547fb4ff99fba046c35a8db09b0340246c089d31ff22a2c58d8d651c4e07742b58fdf1fba226c6c089d320123fe45458b1b1aca389c0ee856b1fbe3f745918cf3191231dc7ec85371cea2d4454e89c31ae23f146418ce318fe2b6c6728b4909562c5c48b8e511d063b3c4af8a991bae407c64f8b7517162df450e8d3118c63f5c65b4b498d6a283c80f4fd99ff236044e9900915162c6c6b28e2703ba15ac7ef8fdd2036226c81f4fd596b21c4c7244ff99b0227347f98ee11c463f7444d89cd164630a46598c8915b63f146418ce520661ad4507901e997314a46a24d81a01235c47e28c8316462b6c7038fdd1b022a2c53f8f831912339481988cb113638a458d8d651c4e07742b58cf298eb11ac6804d81a012381c7ee889b1b0130c65428c309b03360471381dd0ad633cc56d8fc5190640247038fdd18ea33944de8d711646322463b8f83166a185c73a8cb909563f2c02a8eb71d9e02646af89f7039a186460e4d81a012381c7ee89bd1ae23fcc7e28c8316462b6c6b28df31912339481986b5119638a458d8a8518a23f2c7704f3f89623faa714ca231442073265cc6b5041e32e263ad0091c0e3f744de8fc519062b6c80d8a1919ca31d464490330d6a370263acadb1f8a320c67289bd166a31d47f78fcb1a4e401a63ac9bd0d6a3f2a6f9cb231e763e0c5428b1aa0372cfc59189ab1a663d1c0ee8e271aca2c6c542901a9c0f3fcc4be8e23133e31dc5428a7f19123b84618c9d91fc940266b88ce318fe2c8c56d8cf9190a32a458b820f201230c47038bff1be631d47ee8e29153a2a7c54d8f3f0a6e23f432e8b131b022d2c1ca8c9715b62b145638e2719fa33d470986e71132324c69d8e709b0307742b58cf3191231dc73a8b511532375c64f8b7517162df45888fd718c53cfe54d8a9f17fe33e46428b4b072a325c6548b17069a35c459f8b2315b62b145638d331f4207746448e2719fa31dc47e865d19ea2c4c70985bd15662bb479f86e711322dc45b68b5916a230cc6498d931cea368c7108d81181a30546ff8b109c5337cc8048c311c0e31d47ee8a0f13762ffc4f089cd139e33e46428b4b072a325c6548b17164630a45348a67196638b474f8c891d82362c0e88cf31f4215ac0ee8e271e8a38a46048c951c9237747fc8b5910ae364a63acbff139a33e46428b4b072a325c6548b17041e35fc6b88ff312fa2b6c5628ac71c463f7c63b8ee10ad626ac6448a9d153e2a6c0ee8537155e389c73b8b51153232345e48c7516a22c5c1078adb1792375c5c58b7d1faa2c4263acb130bf621ac67a8e1302ee1b9c6c58cff187e3bec7a28c091c92308c71d8a031cb217a45c88b10988b33d464dc44919292a665c38dd69fab3f5c5a24f3f95da2b145638ac317fa384c60486e71c9230fc4e2884e9be7381c61890091be6226c7ee4df3939a33e46548b171fe625f47118fdf1dc226ac29b8e771f9f2d448064e07986233e46548b170d6a381c4dd8a0f1b81381e61889cd201233e46548b17041e35c47f9897d1fba388c7ef8c771dc226ac54e85371cee2d445268dd694c309c470d4a4d99522c5c5a88c891afe2b6c68a8b6f16ea2e1c5c58b7d191a2c445a28fd7162629344658a0313d229847b48d56949b39240608c22961f33fc77d4fd7955e0c340e48ccd9df630b47df4c31a01233e46428b4b072a325c6b88ff312fa2c8c56d8ac5158e30c453f8a9f15363e0c4cf8c891fba33cc7d0856b0a6e07746c78e27199a2ffc44d88fd0cba33f467a8b131c261b9c44c8c931a7639c2666ccf9195226d458b4c31a01233e46428ff312fa2c8c5348a671862402467c8c8516960e546548a97199a2ffc7eb87c3113623f432e8b1313fe322459a8a0f152e2c5c10786b51ae22c8c4ea89d7161e185c52681dd0ad633cc6448c771cea357c7038d489faf2ffc54b900919f232145a58395192e35c47f9897d1fba388c63b8ee1191233cc7d0856b0c2e077473b8fd719f23f747118c77191233cc2b581dd190a2d2c1ca8c9707a2325467c8fdd1c4631dc6448cf30ad607747138d6513ae27546548b17041e32145a58ff312fa2b6c5348d5f03361fb45868edf16a627046eb8e4117160034588864b1f9d3f5e7a282630c2631c47528c3b1fae2abc67c8fdd1c4631dc6448cf30ad607747138ff312fa39dc4eb89d519522c5c1078c8516960e546bf8ac514d22b1c5fc8df317fe112467a85011e7d37ce4e48b9f161a3d0c5a98c8d170e375a7ebcc951be63f5a666d0091ae23fcc4be8ccd1c4631dc7708c891f42185c73b8cf919522c5c1078fd51abd33368048cf919522c5c6b88ff316463f746668a0f19522c5c35a86171f4232247fb8b34999b333467c8fdd141e32a458b86b51fed333677089b51ce930c67ad8e9f18a2) (ReplayFast.packedGroup 6 0x284c646863f1c2930f667c8cd92012164c58983d10f6a144c05e8bff1b0232145a58395192e32a458b88cb1266083c6b88b3f1646322463b8b351cea30f480480bd152a2cfc6688d3303ba32548108e14987b33d471381dd1a663f9c5c18c3c9c6332b47f449f9964631dc59a8e7513f22e0c7854c3d86da27e47854e15957e2b14563809d0b7a368461e8e14a043275c4ea90091ae2338c31f8d5f193e066c8108a9899b3360467c8c8516960e5464b8ca9162e24cc8048ff312fa2c8c66c8e311b0233e480480bd1fbe32247d08a0d20013f7e80480bd19b2360467c8c8516960e5464b8ca9162e1fec465893315b634546b88b3f164631dc59a8e7519a234cc0ee8e2719fa3f7c8048a95152e33e46428b4b072a32a46b88adb158a2b1c61a862f0c2630ec57f8c0b0532381c67a4aff962e232c0e6897914b2308a7efcb131fbe402454b8cf919522c5c4658adb1a2a35c45628ac71586027432c8aa90c2630ec7098e1518161fa44bc84b1183d3f7e5088fdf19e938c67c18c511b1e3224679856b03ba389c67e8e31025640fc7d04e31a01233e46548b170ff6232c6428b4b072a2b6c68a8d711fe62b145348a67158e38b47188ee11d82362c6a98b1314223f7c67a809d0cb238543f48afea07f3f9c7eeca0d17063c226a9ca75158e2b0c3178d529fbf0a6435489791a9e12c46ab4e07813a384a66ccd8119f232a458b88cb12662b6c68a90091ae23fcc4be8b2319b229fc0958f831b1e32247d08b831fce25e43378f0b0c32298c6ab4cd99b0233e46548b171196083c8048d711fe625f45918cd9017a31446c78ee11c0e07344fb8d5e99b3360467c8ca9162e24cc7f9897d164633646c08cf91fbe3e8450690009fbf360467c8ca9162e232c1078d711646322463b8b351cea381c0e689f71abd33667c18c511b1e32247708cd11f41381e67c8adb195218646114d8199f232a458b893320123fcc5918be705b2099c0f5902b18a232247708fa11fce401a804cd711f8a320c5918adb158a2b1c8048d811c0e274c66c8a8b153e2a6c58d8d651c4e2d0c0ee856b1fbe33cc7ee8c891376283c63b903f17fe294c81f8d811c0e274c8048cd915162c6c6b28e2703ba15ac7ef8fdd19e62a6c54f8a9d0a6e3a8480d4a539cea2d44529901b1a762ffc50789bb1aca2b1456386b51c92382460488b11fa632bc6864d3b962e23f432e8d0d196e384c3738899192634ec7384a5396a23e344548a530de93a865ff8a0f1aca2d0c4e98fc51906338c56d8ac5158e2b0c6728ea117fe283c4dd8d6513a62b1456381470f8623f47ca8d0d1c261b9c1228c3f19823f4c7a58c09169a2d647244ea1962e1f0c47e865d1f2a343465b8e1315662bb42de81770dce22647508c3f1926213c7cd8aa1181a142c2bd8c9f17d62e047fd8d62a07f381c66c89d320122a2c58d8d651c4e07742b58cf3191231dc7ef8fdd141e26ec7e28c8316462b6c81f901f20361ad44af8ce50a6e12ac73a8b511d06030460e4cd99fe6381c4e68ee11c463f745078b23185232cc6448adb1f8a320c67290330d6a407c80489d319b207742b58cf29c0f36048048625072a325c6b88ff312fa3f146418b3f16462b6c5628ac71c0e3f747ec8aaf1f9a29fc54f8a9b0a6e3e0c6c78c8919ca40cc46589b517fe23f432e8db3144628846108f5d06da32dc7138cfd182a2bb467a8e130b7a3f426d9ccd903ba15ac67949b595b63f146418ce5136a40ca7e6cb231f9a3e0c64490091fe631447708625072a325c7ab8e071fba36cc66c81dd0ad633ca7e8cfd1113136ce6448adb1f8a320c67290330d6a283c7fb4fcd9b023f645f990091c0e3f7431283951ae22a5c30b8fcd17fe36cc644865d1b063f146418adb184227fc65b4d8399b207742b58cf29f9b3f6430b90091c0e3f746b88ff316463f346448fe318623b844da8e749b672ffc5078fc519062c8c63b8b351be639d408d8d6516863f4c3848c931b662c5c32e8cb71a76360a6d9c9d713aa1ad41078db31c113f367e28c8316462b6c63b8b351f9a39d435a80551d6e12ac76780991abe27dc0e6897919ca296460e4fd9a012381c7ee8a0f0c4a0e546b88ff312fa3f146418b2315b62b14563901b1fb22ffc6ba8a8b14fe2a7c54d8d7f1f06322467290330d6a083c0a389330e5a36ac56d8fc51906339481988cb20122a6c54f8bff0c4a0e5464b8d71167e2b145638ac30f8623f432e8ea5144628846108f5d06da32dc7138c95086e33d47a88e130c3a0d9c6ca82449d4b33640ee856b19e536ae6c78b831dfe3cac050817f114a2d14679856b03ba389c6b28b1b1446289c7048d5f1f1626e46468c17155a09245e189b31b5633d4709817718e23a947df8f851df135d67ec90091c0e3f743128395192e29a45338d751fb22ffc804901b1b02381c7ee8625072a325c6b88a971a722a5c7ec8bff2012406c6c08e071fba18941ca8c971ae23f146418adb1d3a3f8c46588fd0cba33cc2b581dd1c4e336467e8f4519ea288c5108c210e120db465b8c931ff13a765ff8a0f1f8a320c56d8c891e762cd46f98d6516863f4c30980b50e1230ec74e8cc1192633943e188fd0cba3e546868d61028e24cc7a590070c3a10dc2838cf09ac32c5c7f78cb7200e2acc57685bd05da35847108ed9160a36747a54d399a7232246188fc90ad6))) (q (q (ReplayFast.packedGroup 6 0x3f267f98b230256099c8094ec196463b047c18c891f922ed46c08fe3203635c45918ec11f06322456d8fc519063394819820f1fe63144804812b1dc225f41338d8f167618941ca8c971eae35fc6468bc915761fec4658ac71586389c6b28b1b15962bec8078cb720222ed47e28c8315b62c8c7608f83191236043128395192e40247f1901b02563d5c6b28b1b201e32dc57d8d7119ca40cc1078ff318a23b844be82671b1e2cec6bf8c8d17922aec3fd88cb0b263d847ca863f1fe20e8467a8a111e7d3fc67f88827206e408a808ccfd14ea40445088bff0cb23cfc67a50119552098c61b8c7119b240447ca863f18613f260ee856b19e5341e5c88dfe986336842808ef8a02312a44bc89f71abd336625883631fd5408e4bc866f0bb618647f54f3f85321aa44bc8d4f1e7d2ed66b88b231d823e0c6448adb1f8a320c6729033041e3fcc62890091b023f8c80d812b1dc225f41338d8f13ae27544e4820516a6375c5c58d4d1d8236043128395192e40247f1901b02563d5c5918f83191233cc2b581dd1c4e359458d8acb1afe2aec5608ac715862ed47f98b231d8231448048d811fc6406c0958ee112fa099c6c78625072a325c7ab8abb1f06322456d8fc51906339481981471ae2408c6468bc91ec23e54206901119b12ed667e8a750c5e2bb46a982630e1233fc6498e210e96198c77d8bb518953536043830d202d2cee4eb89d51532357c5a98b3a9ec3275c4ea820f139232441024fe39b022c8c7608f8319122b6c7e28c8319ca40cc4998c5120123fcc4be8fe31ec22a2c0f58d8f17063d647848a1b196e35346794f6195b63f146418ce5206624cc3128395192e3fcc7ab8ee11ec22b6c7e28c8319ca2bec7fa90069ec32c6c6b28e2703ba15ac6794f599f8a320c56d87550a0e3d627f1cb231d823fcc4be900918a23f8c77081eb1b1e2e0c6bf8a8b157e36047c18c8915b63f146418ce52066232c49981470c4a0e5464b8d71141a3cac7848c15086e141c6798b4519e215ac5e381dd1c4e359458d8f6117fe30c45ff8abf19122b6c7e28c8319ca40cc81183d1191a341c64a4c3199fa2bb46a987091926365c60681c91e0a3232683c63f1a0d3f8e5918ec11f06322456d8fc51906339481989331fe625f47f18a0d2012048c55f8b231d823e0c4f18c8915b63f146418ce5206624cc5348a67105e401c77f84370a0e2dd45c08cf11afe32340e48ef70d263cec7344fe399a2363a79dcafb1fe93f968078fe49d8336043128395192e40246b88ff31f8a320c5918adb150a29fc16c80bd20363b045068ab119ca3cec6448fe3186224cc4658ee11f9239d42b58b8303ba3c247138cfd182a1d5421b85071aca33c458d8c211ec232dc5ff8d5315da184c3848c3b192640ec6cb8cf506ce326a79dcadb1f8a320c6c0900905b202f480d8ec119ca2ac45068a95152e2a146b88b231e7631dc59a8df31cea30c46b28b8319a23fec49987991d622c5c7f78ecf0bea38546b28b43201235c46a9862f0c2602d461d8cc1207636946868d9b1f29385665b8e1517fe17ec2548fd31eca3e54131809d204227e270ac5f512f227dc6af49f9986e36826cdc299089225e2760cd81201202f480d82d9150a3f146418adb1d82164c1e88bff1b3632244fc8cb718423f926cdcec117fe0f4428985931f8a320c6c09009017a406c16c8a9516463cec63b8b351be63e5473a8c311a1a366c8048cd10f323b3c8108e149b3732dc58b893319a13d963128395167e343467a8f6493f32afc5918ff314fe32246188ee11cea2e0c7f1893315b63f146418ce51afe18941ca8c97141a3cac7848fc9086e141c2b58cf103ba2d1464a8bc706ce408c6468cd98c7e3fc2760cd81150a35c47608c891fc630c44658e291636359471381dd0ad63f22760cadb1f8a320c6728d81201202f480d82d91ae22cd46f98d651c4e07742b58ec119b23fba760cb2318ee39d45c18b351e763b044fc8f091e1625e4500844313ea04042fa875f1a163b3c30c90271b353b0609e8eb10bea25e433785db0c32342a66cd00919e62c8c16c8c8918ee39d449980bd19a2406a6c0d0091fe625f45918cf9190a32a45a58b17072a24cc64b8d8119b23b046c08cf919522c5c4998cad20123fcc5918a7f017a30f47d08fe7141a3fa47848ee1200530f68048c3d156202f454a8a9719b22ffc6c08cf9190a2d2c1ca8c9719522c5c4998147041e2cfc5918c8918ee2cd473a8cd11a6607747138f4504c630dc6c58bff192e3d1405a8cc119fa389c8048da5192a112467a809d17f9362e58985fb095233d464a809d20423682760cf8318a2363c6448cf30ad607747608cf9191233cc2b581dd1c4e2ffc6428b4b072a32a458b89332012164c2898b1319ea362c0958fa11fce2e0c5068f089b1729a45338e2d1b1640ea760ccfd1d8204ac81f8fa09d83402453a8bff19522c5c465820f190a35c47f98adb14d2299c5638ac31c5a3b847608aa9109e354c6048a091626308c4358f6906da2dbc5645011981a142c8088c8ca0772b14563809d207536966718ac5158640846d28c0d0a16404464f4c3da01202f454a8a7f19b22ffc6c08cf9190a2d2c1ca8c9719522c5c46589331afe35c47f98b230b26144c3da83d1162630f46798fa10ad63f9c0ee836d1c4e325467a89f91c623b8473a8b831e12) (ReplayFast.packedGroup 6 0x3c62601c7c31fed3ca65b18f2894c72bc457b8e349fcf2bb47f34f679ece312a500cc291ece346a677cc551a3d38961a18e409b5f1dfc6d74c9396f23caa61cc181183d312e68d8b2c9aa71a647804b3d9ef2315a6aeccdf1aba2a446148c4f18fe346a548cf7914c93d7e62a8f5ea0772fa47e24daf857236ba7b6c00d1ed934a667a877f1b5d40b666b8ef693f312bc6d74e1394923c9a6abc2dd1c912a7e3d88ef6958b29247b74a4d9416148c6b14b4b97160d341078905077e37fc5b88dd69c5b02a436281391b8d3cee7428d0a9f2f179c3374fe7828a142c6cb4f5989620e3c6e24b698bce229c4bc4b6b96d62da47294ca39946342a639cb6b020a044c6b68a5d1a1536a63bf86a91b51339e5598c7f16ea2e145bc8b811a62318c6738c9e9c97270c5068f091e0e2dbc5b681051af2392c6858e5d94963972533c6af12be3ac45338e82a0573ac47264a6796da3c227b8c5b513862dbc5b68f711c992f965c18efe985f30bc77c4a6985321aa40548da8997f12ac0e38cbe9d832e3435a89331b6e22943b98ec09ec7292c7b14ac38a0e308a563cb911eb5403668a808720392a6668a85e920392c8e39f8c1e988b325c6228e269fcb1e3c6c94ed39976300476984729e17013473a4fc98efe36da7f9c619149625b47f9501b8532371a7f9cb911cb140ce0828c1ea01340246314fd593863f5259fcfdd1f4133e677f88a51c113b0677f8b6b1ca540266c38c9e9ae3283c56dc11b1c113f167e28c8315b635c48048ec113c233e459f8c8919ca40cc1078ff320363f245a88dd71d822cfc6448adb1f8a320c67290331e16274c67c8fe5196e40247f9901b16462dbc7ad89e11f922df45c58d7f1ae2083c5a88a99191a2f248068abb119618941ca8c97158e2b0c6798b450ad608fc12481dd1c4e33f46b28b1b15962bec60e8cf1183e29a4554826318e233fc7518fbf1df6156c6af8be51c0529a65ff865912f21cfc67a4b2399e615ac0ee8e271aca2c6c57d8cd89fe73f146418adb1d822cfc6448ce52066083c6b88ff316a23e327f9cec113a633e459f8c8913c23fcc5918cf30ad607747138d6516362a2c809900902463b044e98cf91afe2cfc6448adb1f8a320c672903312663c2c7f28cb716722e046468ab116f227845348a67168a09245978693201639a27adc0c11486396259fccf91e163b044f089d3201235c459f8f5b205631cc5a88f591fba1e647678f8c99f33b046b88cf919522c5c1078fe716a2375c67c8f0b16262b6c6548d15162e24cc5088fe71f2e3cec7d08d7f1ae2083c7608b51153227345918c29201204ac6598c8d179227846428a6714d238b466b8b4b072a325c679856b03ba2ac45c58b7d16222d1411f8fbf149a209c2548c9499c711fc6d04f3b9d82278467c90091e162c4c56d8ca91a2a2c5c4998f3b14223f9c7cb8d71041e2d4454c8ab1190a2d2c1ca8c97167e338c5628ac71912327c7ad8a9f153604ac69981dd1c4e33f453a8d5717fe17ec2548cf5192a384c31f89f89aaf33e47858b1315b632a468a8b171d82355c4658d710cde030461149f993f205da6abc4b106c6355a7cbcb831f2d3f9e7858cf9162628446548b1712662b6c68a8ec113c240248158fc919123e847f38b39205a3c1c5b78b6d020a392460f8a031ed234a279dccf919522c5c7608f3b16a2403279dcf3b191233e46548b1712663c2c5898ec113c240247e48fa1201a2db459c4f3b99f232a458b8ec113c240248158b5120193c2e76089cd13a640246b88fc519062c8c6148b3f15b63c2c6bf8f3b16a240ec6729033041e2a645488b3d20762b6c7e28c8319ca40cc1078ec11e762d446b88b831a6d2cf680d8c73196632345d58bc9167a35345c58dd6967b2b043128395192e2afc5638ac3167a359458d8acb165633f453a862f15da354c6258709187212b477d4b3d9c4e2cf2548cec11e762d4481d8adb1f8a320c672900d206540ee7608f3b16a23c2c80489e113a635c47e28c83167e2b6c6448f5b18e640ec76089d31e1627846448f5b1e762cfc8048c7316a235c41078f8ca07733947f78fdd0f323b3c7c64f3b9d82274c7858d7f13c240247e28c8315b640ac7e48c892036339481989331e7640ec7608f0b13c240248158c891f92406c56d8fc51906339479d9033126640345b68a0d1e1140ee5068f0916f22e046468625072a325c7f98b2319e62d142b5824903ba389c67e8d651aa62c6c1318a8b18e2350c8094f3b93a633cc2b581dd1c4e359479d8b1a9e173b044f090091ae229a45338cf9190a32a45a58b17072a083c64b8f0b16a2403481d8cf30ad6077467e8d5304c62a440958f8d1f4140ee67c8ca9162e3b047858b51201a35c41078a99190a2d2c1ca8c971266402455f89e119c631fc59f8adb1912327c7ad812b2076402476089e119123d6c0958d7119f232a458b820f1e162d4454c8ce3193e40346428b4b072a325c55f8b3f15b630547f38d3303ba33f43178aed1aa61c246498d970392389281dcfdd1a6626ac0ee8cfd1aa6098c6388dd716ea2e2c5be8b1119ce318a785ccf9190a2d2c1ca8c9719522c5c465893315b6345476089e1201235c48158c8919e615ac0ee8e271f923e847f3902d0cde0db45ff84c519ea3c2c67e903b19de354a785c933201a2dc45b68f091e1628045318c031aad)) (q (ReplayFast.packedGroup 6 0x27345d08c97193a3a5c6748a9116a613f481180551d9e2cec64b8c9d0ad633cc4e68f65155e2fdc7138ea119d22a9a750cc4b18fe3a8464f4e979a662d0c7b34eb39de22d0c0cd8f67189632746998c7f0ad633cc64f8da916fa1d8c4bf8eb307b23a3474b8a3d16393ace6af8b3b16ca378c31e8eb31aaa36d422d8ff69b532abc750cc6304923a82553ca7713722d4c811895f1d022fd435a8d030af201547678e790ca23a4c2558bf91a122a5c5148f1518fa343c5538ad515de2e2c6558ce51b5234c434d866917b63e1677480b49b53194474a86b5162e12946d4829919e92fde6128c59167a268a5d0cc971742325c5fb8c971f0a3d4c7c28da51f0a325c64e8e47192e32742b58c292022051c43381431d5e2c5c6818e8b1cf23d245c38be916a622a4707857917f2282c7b28d0913ea27cc5538a29098631f478a8e43195627f46bb8d1303853d266598cf3191140465c38a0b1471391e6998a009b4b30a464b8da5193a15ac72381471a0615e47b289cd19e632247c18a83150229dc54b8ebf016a134c5148c7d15de40426d2cc971b4a3d247c48d8513aa360c5864bf7993a15ac7ed8e751ce633a47bc8bf71c8d2e865d08c971a72325c6148ff91852325c7ef8c9d192a15ac6f58e469ff3408450089cd1ea63fe443381431d5e1abc4548c9d0ad633cc6448f8315062a044d18cdf192a275450589a91fb60b2c0c9819b1d2e388c6ac84fd1fee12d44e44ff99416381a5d0ce73193a15ac7ed90211cea33a47bc89cd1e653a766cd8c7c9bd72d4c5c38deb1d5e22a44758d3c9bd72e1c5058a389a7333a45488d391bd62d0c5968c9d0ad6391a6f5cce91a722e1c6f58e9d204537ae08d84fd19d2282c7788b431f12064c0cd8f6710ce3abc66f8e970d5e22a464a8ff7096a357a764cbad15de3b225fbc9cd19e6322463b8f329d3b1abc7578a0b14713d4e4e889d71ea63ce26f4cc4f193a34ca810d0211c8d37be6f788731bd1391e6598cf3191140462e890109e9332cc6448c9d1e913e167c28e27170e2fb46748a911ef234e47238ce9152234e47bc8e9d1b05391e7788b431f12064c4338eaf1d3222a4357852909fa066c6d88e0f1abe391c5ff8b55180e2fdc6c9828d18623aec6608ba11bd5378e3b18de29d3b219c75786af20463a6269cc99d1d223bc27c2cc2518b2337c5008b3d134536565d28e6c95af270c5ab8ad69f030a741178f80a053292c8144ea589563f8a6d5cb991cb935d677d874b1c392c8e28988cb182a2c8c6a649b387a223ac6af89b31b992a6e23f8a7515363682591cff312f22c8c60e4d17970624cc5068cd11dc231444728d1719423faa4ffc5db1a153e8e5bc8fa29adf26f46b74d83942a381a7e8c74f1a2138c650c89c116ae0edc7188e409b672be41388da30fa21be47374d5396f2354a62acc551ce540ae8158efe936b19a46ef4c5598aa346a61acb531c813d967b28d651c4e309462c89a3186a2cf27e6ca4b14b20eea6e3c21d1b8d3f665068c92a07f405c5c28f09194240fa80fc973115a39ba550c53f17ba37e27e4ca0f02163f225a6cb3d13453f1e52286e91f8d334e5688acd19a53d2e5ec8ee6995f2cf44d14e579cae186472e4d3b948a164c6e24ea19f2a31046184da59b4a25f2529c31b0a0e342a703cb8714712b6e2158ada9817283c4178aff88563bfa61accdf140140066208cd714c638fa7efccdf140138c635a89c31c921f9c6e04ac9937a091c62d503f803a3faa801c42b1f953d1668887fb19b212a47a24bfd8f862ff46e08ff713763e024fcca0f1b86318450189f89c43400c7104bfd8e861b347c04d8b9a221fec32e8cd91e8b255c6304fe996f63fa26d4cbff028a129465b8da919e9400e6908efa9fd322e46b14c3d845e0a7466e4cad88560edc66e502797ea3902669c5bd19a536966bf8d2c9b5f283c6d74d29941e2ffc2528d289e43130c2918f189d37318c6328e9b1a323c8258dc0ef00fa3e02795cdd711aa383a6a9c3711aa63caa7b2c625072a325c7b28b1b151a2a3c4d18b3d1b4a32742b55021993a15aa59ecb3d134e315a7b2cf35191233cc64e856a9b4b30a46d289d3139a33cc58d8c89151632ca7e9ca0b1e09366e577806b0d35369670a8b1b13b233cc6448f389c2b2a146458f829f4f2d0c7d38a89150e38525a1ca831502385659e89a29be716746aa8d8099f31ad44998cf89d632834454859d1d62355467c4f399e7230a259acb871416051c51c4f8d9d9e3e3264dcbe91bad30c641b8ddca047283c4dc811b09fa382256dca0f13722b6a617ca7508fe18fc6178da09e1b2df419e8e0e9d233e2475786af141632e279fcb9f1e853e565e48f94946331c4771499d941e177c4df8b5f16a2287c5c3899d1b0e050c7578e791d063a0435788a91c1236046eb87730fea28c46b6499d970e283c2ef89bf133a2d444e68f3f1c121bcc78188671d5e3a444548f0c946328c478a4f3f96a2273432880551d223b3c7864f8994162e1c7c44fb396fa0cf47d94f959f2a3d0a7f8cef91f2b0b4477a4f61989a3bd2790cd91164e02947904f0d9bae383c46a8f0ca0231a6c0f384a517f52cee5be84db1c1d3f065c18fc11dfd3f8e60e801d1a613b4657785d11b4d3bb65188a5d05ba197478a8ed11dd936064dd8a0f0f863702677c9cd19be33ba5dac4c30076) (ReplayFast.packedGroup 6 0x2a2c542856b1a6629046798c8918792c8e6b38afd19ca35346018afb1b12306c2f38b229c333e6c04e81e91876334a6dcc2491b2128be5958a2f0b2612a46824ebb951a2a3c5ce4ced959e2b2c0358aef19da3d7a6d4cf65190a15e463e8acf15962a3c5468da900d6323c5ce883e9b53359c5ff8f65190a15e463e8bdf1a122bf4672900f18060d340a38afb156228bc65b85571b5230543db89c51a9a354451b8ca519e615ac6c48c1b0bce0dec7f98d4b1c5b3e7460e4ca5984e2b3c5658a8b150a322464f8f7d17922e9454f8ca51bf128de6b38afd19ca403c5178cb71a9a3054601834d0e5a2cac57d8a8b150a2e2c0428c191722307460f82d51a960dec51b8d89192a34142b58b1519e62c8c7168c8900fa33724e2cd671b52305457e8ce5180624cc5478a8d1e9a27148138fa11346322479f8b3c9e9b3d94642857918fa2f7c5678acb151e2a345d28df9173a20fa6d4cd6715fa403c6728d09145e32dc57d8a8f151a36a47fa8db51f42322479f89a718ae268a6d4cd6715fa32147b2900f19ca34242bc8a2f196e2ac463e8bdf1806051c57d8da91e9a3aec6dc8e191f2635445dd8f89202e3ed425b8aa09b5332147b2857918fa2f7c5678acb151e2a346d48d2d180624cc5478a8d15162a145d289a3167a3cfc8098c8916362cfa6d4cdf9173a20fa6dacf65190a15e463e8f4d1b6a300c0a38a0b170e28e26dacf9317923862550c0071bbd38665758ab106422b045478a8d1cce31743498f799df60d7c77a4f939afe2a3c5468c8d1e7e269c62b89a29d77300c1a68631028e309c57d8b7517922f345e090171aa2021464f8c19168a2d9c5c8803107de34947f54f4d9a5a2a3c5458a8504ce404c4d38a8d18ae268a6dccac117be2eb45678acb151a37e4229837919fe2efc77d8b63047e36e2805c4b717a6377a4e2cd2d180624cc5458a851efa32247d089c52016401c7a649c59a5a2a2c542822f1389409e0af8fdc938b0a747a64bbb9ace2bf46728c03028e2bec6a89017096e2d745dd8bb715d62eb46ef869109c631a470d86631cd627148138eea945f2bec66c8a1112ae300c3fd8b2b18c2371449c8a451a092906601893315f6283481f4f5f95a22b2c53a87889a13359c57e8f6519ca403c60187fb16562bec6848bff08fe0e842068cb719b228447af8a411b863d646e28a2f183e1aa460e8b151cb2186467e4f5f9ace2bec57e8c8519ca336460187fb0af22b3c5658c7d12ae2f7c46b8f5f18c2323c5048c0d1d7534266bf8d2d1eca32142bc8d091806083c57e8afb159e2b2c5478a8d15162a1473389a3173a38ac349853509c611b459e883f191e2fd446b8c7d15ba2ac47c98f791e7e32246798e190ad6405c64e8bdd1542325c5db8b5d174a3eb46fe9013191a112c58d8b871e562c8275dceeb107d38666b38d7f15fa403c6018afb18262e4c7ba8cb7080638746d18e1914123c9c1628c8d17923eb279fcc2915162a1480c4c039ace2bf457d8d1119c93dd65208b931ee93de66b38afd201e2bec60685a30df2405c65b8b9314823c9a6f9c5fb0c9a3182553ca110cce3dca7d8caaf1f612a466748a909dbb30a46f48c7f1a353d7e6b38a1115aa2bec4ab8ce51a2233643fd8dc49ebb332c654857894cb347c68d8c29134e04ac5324cab939a275468d8c4b185202f45324d6b93ae27543b18b3b16ca2d4c7d98d6a9ecf33bc66f8f669907309462c89a3167a337c5004d679ace320c7b28cab1a11356e5458d2d150a3dea6b2c97d1a5b35fc6964d679ace35947138d5b1eba3d7a4d3c9a51342269c7784eb39742325c6748a911d663b745538edd1d662e8464b8d1f18fe37a464b8ce9152237cc6748f791a3e31fc4f08c03192e313c66f8c9517d226e450787c31b8137ce6f98c97193a15ac68f8c7f19e63cfc64f4aa79de22d0c5538d1f193a31fc2b58de91a3e31fc6798f3f193d30c66128c59169937ce5be8c9d0ad6347c63f8b53189e33cc66f8c89192a32cc59685df1be623ac6eb4c039d32194276eceb319d22a445078ba1192e273427e811b1dba27347598ce91742325c64e8c0319d22a445a984fd204601547678b3b192e32742b58cf3139a2abc6188ce9168530c66258c7f193e318c1248c311d7631045cf8f42980734cc5a18f669dbb3bc45a1819b1ece312c64e8d3319be31fc2b58c9519e6327c79f876312fe3b742ce8d5518053b7659d8d5f16ca3ecc31e8d551dba12d47fb4f3f955e318c1248c311d76310479f4eb399d22a445d08c971d6636d47598ba1192e347c63f8de9192e32742b58d1f19d22a444dc8b53141e3d946d48ce9168536a66d48b7d1b4a33bc2ef8cf31c4e327c7408cc118613a0674085df16fa26e45a98a0f1a061ad41078e491b8202b46eb4d0397ea35942ef8a1f16fa26e45a98b5f17f2283c6848d030af240c45be8b5317f2257c02a8e791d063b3c6eb80d914523c52818cd291c1237043bf877319ea28a463e8ad5004632ac672903119963a8445486f5140a3bb47414e819d022d3c4af86f51c9e37040568dd69b4b40845964db59de22d0c68f8c9d18fe15ac5538da91bd12a9e2948a0f20422cb42ef8b511a8a3c3476780549d433cac6eb8edf17ef301c6f3c5211bcd36a668f8c7f19e636a464f4e979dce138a759cce91522283c5d08c97139a13f408d8eb319d2))))) (q (q (q (ReplayFast.packedGroup 6 0x2a2c542846b20523f5460e8c51183e3e3c7704c279ace34b45468a8f13462cf473386e719e615ac64e8c971a12301c57e8ce51806232c57d8a8b150a306c6138c05162a292428989cb202e14fc30e864b1962404c590846b163620440e64a499ace34b4679856b1b1232745478a8d1cce1b9c6138c05162a306c4d18b3d0a6a1a0c5518abf192e0e546848afd19ca300c57d8a8b150a29241e88c97180e300c4658afb1b6a3fcc60e8c1f0e7e2b8c6b28d2d07a2301c60188cb0e5a2a2c54281390e7e14445b489171636371a571cae30a21292680b8da9149204d48098b1b1a2e3e845918bcd1ae9272e6968513180e300c4658afb15162a146da8ff3183a307c39f89790a222c6c235901310ae32c2571c46b1961301604e8cd2984f359c6b28d2d19e615ac60d8a8d151e268c59e8c9d192e34246038afd19ca300c465872d15f62a2c5428bff081a155c6c48b15184e359c6968cf30ad632742ab8b15081a36245ff8c1b151a2a3c4d18b3d1cce138c5518c97072a34246038afd19ca300c46585c915f62a2c5428da9149204d44448bdd20262c8458d8d17102208744bc8fa1039a30545e689171bc231446088ee10fda3012613d0171b6a3fcc60e8c1f02721cfc2888b6908d6245c58d8cb11b8f31446c78ee102d602a46e38b2094933d9464b83951b520bdc55f8c850af232c45ec8a4918fa2bac5ed8ee49d773e147af4da993ca12dc7cf4d099a122a3c5468da9183615ac6798c891e7e269c62b89a29b5336a47b28c850af228a463e8aeb1a122b445658a8f151a29d431785331d56098a684cda9157e34246428f650af22a3c5468ebb17fe10343178c2715c62b4c63e89cb149232c464e856b19e6322479f89a718ae268a571cda91d7610345718d671b522afc75d840d0aae18bc6848f65190a15e46138afb15fa33945179017145231f45ed8aeb1cc21bec34989710bda1f142718acf1b4e148c7c94da79ace34246d48ebb081a3d9464285790c5e309c5148c7d15d62bec57e8ce5145e405c5ed8da70aae2ffc60180d51656389c6cc850319aa159c6de4d9998060a0c20880d51656389c4f28dbf02a2159c66a846b1e8236644db8ed295c736242b58cf319122b8a524cd671a5a35fc0d08a4915fa3394601828315f62a3c5468a8b150a2e6c23585031ede34043bc860516aa405c4d18e67167a1a4c79f9013191a2f4c54f49cb9492300c141841116562a3c5468c951b1232c42b58b9b08d6263c4e58f6b1c2a3cc2567cafb159e2b345458bd11f7e2a7c6fe8f1f19ee3bf46fa4e619cc23d2a6d3ca8f151a2fd46d38e2a945f359c57e8ce518062bec6da8ff3183a307c16a8a2e984f359c57e8c851eca3394601834d028e15e46138afb181a28a463e8321096e405c6da8ff31aa2307464f8c1f19e60b542b58d4b0bce3622571ca8f1e7e269c5468c5713453aee6b38d2d1eca32142bc8a2918fa3aec6d48aeb157e342457e8ce5180624cc5478a8d15162a145718c13096e399c4d18535167a365c79f8d4d191233cc7d0856b1f0232746588fd518a2401c7704ae39ace3d946428579145231f475d8afd19ca300c57d90171fe6307460f82d5145d323e5e78ef6945f35fc6d48abf1a12300c1a68a8f151a399c4d18693167a3cfc6448cf30ad632746588821172a30646a58b75171230341bd8c8d1482362275dcd671b522bac55f8afd19ca2bec5478a8d182a399c29a8d97096e405c6dacc0315f6229c7f98fea9577324464a4c75972a208463a4da99ace342457e8c851eca403c2bc8cb71b5229d45148c7d157636d46588ebb1ace2bbc57e8ce518061fec57d8ad115962a3c54689a31d7e2cf405a8a2f1e7e1e248148c890ba230746798c1f0ad60c3c6c489390dd2318275dcd6715fa32147b2900f196e36a4514857918fa2aec5778a7515a22b2c5478a8d0a663aac1314db5951e2a3464e856b19e6322479f89a718ae268a55dcd6715fa33945958afb08fe196455d8c9512723d1255dcd6715f62bf46728cd918061fec5478a8d162a37cc49c8d890ad633cc6448f3f134e315c4d14a418c7e3bda517cd6715fa339457d8cd899db359c57d8afd19ca33645088c030ff6327460d8cb10b2640a47ac8fea9b53359c57e900f196e28446728c030ff62bec4ab8cd91a76306c2b58cf3151e322479f89a7151a315c4d14e138b360e3c6dd4f759ace29d46018ad115962e4c7ba8779196e384c3178aed0a6534265148d08990306847094d099ace342457e8c851eca33948078c03126615e46408afb15162a1463e8da919da28bc65b8aeb1482359c7b28c850af231f457e900f19ca34246d48ced145e32dc5758bdf1806051c5958acf15962aec6da8ebb1a9a20fc6a88c8f15c638644e28d671a123d94642857918fa36a46768c03028e2bf4672900f145e32dc6da8d4d1aa22b3c5ef8acb1d7620fc6fc8aeb191e2b8c70c8bb1176e096460a8abb146e144c60181471aa20d346138c7f1656306c682856b111e0dec79e8cf31a96318c6328c9f182236e251bca37194a33cc2b58be91645271658a8c9d19fa32542b583d119e628dc6524a419482405c25b89c51c322a842b58d3319e63fd48138c891e9a3df2550cc9d1b12112458a4a419ace2bf46728c03069a2bec6098a411b12306c1bd85e71fe6307460f8bbb85aa229c6a54a419902) (q (ReplayFast.packedGroup 6 0x2932563c825158d3d6e1b18f5a9d4f0edc7534fad955a3eb26c7cb8714713da65218f689f4728347d14dab87f236aa7cacab51f2930d64dc8c349e67363c7994f8b94263e2a7a7cbf31e9d3d0e55a8f429b1f363c4d34ef199d23bc25a1cce916852bee5848d409653187464a5019a03230a2593ca7b14fa2c9a7d4ca8f0af23ea45944afd98ae312c6798c9e98af27346798c9f1a3d2a9e5218aa69ecb3d947e2cbe91f892a362858d2c9aff2e140c08ca69b1f39d44e789d51b1e29fc7704fbf955a2f0c7df4d6598d2335c5768aad1c36207c77a4fab970a3c02696c941191d27ae7708c50a03b34543a7901c93db27b44f58e449a13282c2618f189ebb34247ae50019a1240027bdcd2d1ef5332e6848ccb1f563e7a63dcd0918f532de65b8d669e6f3cdc6b34e779aca39da74fcd091d3d3b866968ee0991b35fc6464e2f9a1238ba71dcd091c7538fe6848e3e9c7b342471e4e719a1239c24cfcd65133d39a66848e68951f34246654d8f9aca363a79fcce51acd40ee6b38ce51a9a32dc54c8b109a1340ec6844ac5931e2b12684cd090ad633cc6448f3f151e269c5468c571345356e2e88ee69a13342457e8d5a9f7b2f7c7de501b8152406a57ecd6715fa339457d8a0f201e336432e89b51c5a300c3fd8a0314663712716cbe918061ad46e0500f97d2359c57e900f196e38b46449013151602d464e8c97072a33946498fa11a9a27945078c030d6a26f444d8dc093cb306c4f28d671c5a322457e8c851eca403c65b8c27141e404c60a8a8519922ae45478a8d1f7e399c34949e5968a2dfc4f28ebb1b1127964f28ad11596051455485d11f3d324e6b38afd190a3d948078cb7184e38b46448a0f202630545428cc9180624cc6498c7516892a16601893316ea2f247d084991e11404e6b38c0312663d946428e2d1912404c7d08499141e2bf46728afb1fea3c245ba8b79168a309c6648c74a02732147b28c2719922ae45078c9d18061ad45e48a8b131a09144288efb17d2404c4de889b150a3f246db8d89162a2f8402e8cd2a027306c3a58aed1c352cf64dc83151b812a161238c030d6a26f46e04a8b951e2a3475f4c75984e2a3c5468aad1f7e399c3494e2d951e3cfc4d38a8d18ae268a613cd7f151e309c6468f3f134e2a3462b89a29d770dec75d85e71c59309e6b38afd19ca2bec6138d2d18ea34246018147151e2a345458a851346356c59e90131a5a2a3454789a3167a3cfc6448cf30ad634246ad8a1518061ad45458a8517fa2a3454789a3167a3cfc6448bd31a12356c5bd8f8114922d1460181471b0d2ff65fe8d88a027360c8094c27a02e282c6134f5f847e3bea7f4ca0b1fd13a5e74b8dde98d72f6c5758c6a9f03359c6968f3f1912285457e900f180624cc5458a85182a3e0401d89b49f0332dc1868fa11f023c224dacd6715fa339457d8d8a96f7359c5468a8f13462cf479f8c891a12356c57e8ce5201e2bec5bd8b81168a3e844da8d67151e2a3473384e31c562bf48078c0d00763d7c65b49b5936a2a3454789a3167a3cfc6448cf30ad6327464b83951cce138c7158afd1b523d7a4dacd8b196d29265478a8d1cce138c7158afd14922b745ed89b494931dac2d18d409ebf0c346ef8d4117b61dac56e4c759ace34b457e8ce515f62a3c5468a8b150a31d480b8f5f14922e1c4e5852313462cf479f901319da32224e5cd2d15162a145c389cb191233cc2b58b1b202618746028d88963734246018147152228542618f189397342460181471e7e2a4450a84c31e3129266bf8c8d151e3cfc4d38a8d18ae268a602cc03028e282c7904f5f9a12356c7af8d7f1806051c6468a151471356e6ad8a8f151a36d679689a299db33cc30e8d890ad53d7e5478f3f134e2a3462b89a298eb35fc6848d5b151e2a344d18b3d1e5a3cfc6468a15184d3aee57d88a712da3faa613cb891806051c51c4d578d9a355a716cc03069a2bec7164d09951e34246448f3f134e2a3462b89a29c5b30646a58b911c5936565ef8d94999315e41908cc89a13359c6848afd19ca403c57d8cf30ad6309c65b8ebb1836291463a89391b123d7c80b853f19d931d66b38afd201e309c65b8cf30ad63aec6728afb19b231d27afcd6715fa403c31c8cb698eb359c57e900f196e306c5228a1118061fec4ab8dba9d77359c57e900f184e32dc60187fb1d7631d46b38c8519e615ac7af8d891eca15e45148c7d15de36d453a8afd201e309c65b8ad115962a3c54686e90a663aac1314c7598ea359c57e8ce515f6336263ac95718c13dd616a8d4a9f1f1fec5218aa69ebf3d946428579145231f45778db5151e2a342e88f5f1d56098a75dcd671eca32142bc8a2918fa2bbc6da8afd201e309c65b8cf30ad6339457d8c0d0c7224e480b8d8917b6174475d4db59ace2bf48078c27196e33cc2b58c9d19ca300c3fd8afb0cb211fc58a8d8919b224e46f94c279ace2a345478ebf016a309c3178aed1ebe2fd453a8ad1159614cc4d18b3d1cce14d47158abf19e615ac64e8d09180e2bf46728c03069a0a0c57d8db51ace34b45768cf30ad6327464b8395180e2bf46728a8b150a304c6d48d971b4630546a68fa11f023e3c658806b08062b726dad0171b6a3dd46588b9518ea2db460c4f7597ea342457e8c851eca403c2bc806b029a31f47ba8d889f1f34b460188cb15f6) (ReplayFast.packedGroup 6 0x32dc68e8f7f18fe36046318bfd027a1e645e88e8d1d9e3bdc6b5894115a1334e7e28cd2988f346c7bf8c291685398e7e28f77072a325c64e856b19e6322421583b71515299e556847f0c7e29d46d0850118cd3aae7e28be11eee0e5464b8c9d0ad633cc6448a9114a233245418eaa9e772c5c683c023201d3e067e28a0d1eee0e5464b8c9d0ad633cc6448f811a0e328c79d8a8b085636041768d550f863fda639c321201d36062158d79200d3cee7c08d0719460edc79d83b713762c5c4da8d811fde257c3288a0d171a3cdc7848f0718e6299a79dc2ed1aaa36026bccb171fde26d2651cfc51eee0e5464b8c9d0ad633cc6448c771c462a445288cc91fdb2a2479689a29a0f2c5c6838cb71f8a24e458b89b5197e28347bb8395192e32742b58cf319123cdc2548b7b0bc2239c2bb8edb1d720abc7f68ea9151608bc0608ca29fdb3f1475c8b17136a32fc5068f77072a325c64e856b19e6322479b8fed15162ce41178b6f16da3c1c6bc810514063cea754c29d200d341e7bb8395192e32bc67e8a751f022fcc576862f1a0e0b5c29a8c371d522f847318c3f1cca311c5fd884f0a6612347874c47813a38340918c469a0f3f147bb8395192e32bc67e862f15da2ac47c08a0d193a15ac6798c891a0e3f1458b89b51fde3ddc1ca8c97193a15ac6798c8918ee12ac6148f832032346c1178fbb0d26339c0f58f091cea1e644758b511f19341e5298c3d162e26d47f784ab1a2209c46d18c851a622e147848d071dae1e62683cb17136a12ac6888c1d04e2368c6068c851a62179c6834caf9f8a309462c8fdf195d3e067e28a0d162e3ddc1ca8c97193a15ac6798c8918ee388c4da84ab15062a044f08b4313463afc7338a8b190630a405a8693105e346c7c08cb719ce34746068c851a623a94780813d0f323ae476b809914b63f142558b1715062a047338693136a2d0c6148d1b1eee0e5464b8c9d0ad63e0465b8ce7141a33cc64489e1151620bc68e8c851d4a3c041768d550f86349a52dcf2d14b63d947bb8395192e33f458b8cb70c5e29dc7138ca9111e37fc5ca8b93152e3a746c94a5b9e6e0a742f3866f12f237fc52d89fe9f0324e458b89b5197e3e041768edb09522dea7c0cfc51eee0e5464b8c9d0ad633cc64489e1151620bc5068be91e0d2dee4ab8c609a4f3f147bb8395192e32742b58cf319122784545811b085636c268ecfc51eee0e5464b8b17190633f453b8b431852346c5418a811cce1a4c64e856b19e632244f08a8b1d7e268c5ea8a0d18ee388c4da84ab19ce34745ff862f1e5a1d0c6058d271fed34765598aed10a22c5c6d18663201e2eb47194bfd9eca3f1458b8f77072a325c64e856b19e612ac4da8d311ff6354462b8b851d4a313c66f8ca9145231f46388fbf18c600c41b883ef1f4604f43cc8e8d1dae35f45b38c751bca0dec31c8c95196e2f846698fc51eee0e5464b8cfd0ba205146038aad15de389c64e856b19e632245fe82711b4614d44288ee719822f7c6db8d1c97fb2c5c68889b499a72a0c5408eaa97c33f145448a871d5536de6c9894105463df263acfc509562c5c4da8d311eee0e5464b8c9d0ad633cc7fd8ea5170a354460c8c5709023efc75c8fa318c52b2e58b89b5010e34425a6c7731dda394a7e1cf6515aa3f0a7bbcb171e6e3d7262bcc9f1a3630a462b8b4318953cce63b8e751ce63ccc5a68f7695a32cc47f5ce75168531ee4e789d51515293e5278a2918f530867e28c9c94a340645484a4f8cf2293c5288c2115f23faa75dccb7162630845474cc9950e2a04645cc8b20312a167e28cdf140230c2807d00f1ec9309e52a8e51962e34444da4c57993e315c68d8a89150e30a46574e5b9f8a1a4c1a58e6b1a3229bc5938e6695173ce45a18b2d1966294e5448a87195d337679c8b4d168633727e1cb131f853fee0a38f371ff6294c4334ffb9ff635a43cc8105141a2fa47834ffb828e3cdc6b4879910ce342c7fd8a5901822a2c5f490069ff72fa40a38d690f323cdc4338ffb1516294c8034ffb941a051c58b8f3710ce342c4da8d691db22fa47f78ffb16de2db472d8a031ca132167b28b17195212dc5148c7c93cb2acc70d4c9396de295c7804a8b9f8a051c58b8f371eba0e5464b8c9d0ad633cc6448e2d10ce269c74c5013969a2d0c7bf4c0397a62f447398c9f1a35269e4ea89a69c5b3f1458b8f371eba0e5464b8f5319d12d365448a871699269e79c89a6936b3d9479f8ad5201f32a47e14d0d949e3fcc58b8f5c96c7293c5288fea9a033f1453c8e669ea32c447a88f5c96b31c4c5ac8d0093bb3d9456c8ad318fa31ec6108ca893d7274c4ec89ea99f72b647384d879b0e318a776c7c30fce3bb26bdca11181e35ea7cccab306223e627ebc23f17a23f5a6abc9bb1aad354e5068d52953f2f3c55b8a9e9b0b361467d4fa793ba3e9a791cb631e453ca653e8f2897f729c45fd4c01944a3002589cb130af132a665485789dbf3b7c6864ccf91d6357a673ccf319cd33e65068cf897db2fb46674c5f9826317a635c4b718d5388655e8e209d8328647604fed853a3fb26cacbad1b29402e5ed900a985f2adc6174a698bf629a27acca111eb13cf61bd8f3c9ee728447b94d49941e35226abcb591aad2cf650e8b3c9e43282c7904fc9937a3f225daca1117693f9e55c8fe69ee3292c7b84a4d8986))) (q (q (ReplayFast.packedGroup 6 0xe5464b8caf19fa389c64e856b19e6322463d89fb14162e1c64d8867028635a476c8e8f10d2291c5cc859d1cfe2e1c4fd8b8f16aa1e3c07a8dd316e63004792898b1c01291e6c98a471f8a3ddc1ca8c97195e33f45778bad162e32742b58f811a1634746b38c9b1db221a42ce8867194629d425589b5183a2abc560806b17be299c7728be11d5a311c5378c7f154629f45e68bc11a62318c4b68e8c948f31f45cb8a47196e35945e68d3116c325b40428dfe948f2e5c5238b6100fe39e45c783631b8636ec74284a905821e3c72a89ad1e213dd60428f7499372e1c5058f0494fb2eb45c38ac1192e33f47138a7914fa2efc71a8ee31f7a17446c98c9516aa1d3464d4c5d975a3172651cfc51f02347461b8f77072a325c6578cfd193a15ac6798c8918f631dc7118e2d1e6e328c5d089e3151626747488d849acf3ddc1ca8c97195e33f458b89b51a223f146068caf162e3ddc1ca8c97193a15ac67989b50956359c62b8bc91aca32dc49c8639192a34c479d8fb10d06356c8074d6595da2b2c6904d67981a2c5c4da84ab007632dc5768acb1a422f340ed8d309a173f147bb8395192e32bc67e8b17193a15ac67989b51796342c6068d67181a2f2c5578f77072a325c67e8b171aca30345578f77072a325c58b89b5095624e431c8c951a62250464786931ab6403a6b2ccb715da2b2c7b08efb1aca002a6b3cc57007632dc5768acb1a423442685cfc51f02099c6518b1717d22f2c5578ac11eee0e5464b8c9d0ad633cc4da84ab1a1634c46b38cb70cba344460e85e91f620d8c005868316f6335c75b8c57175633947df8c8f1e52403c4148bdb1cd93d863a5835f1ec2386a79dcb17136a17a46884d5b95de2f6c6ad4eb78aee3adc03f8d69141e3c643798db099cb2c5c4b9900e9acf12ac58b89b51a1634c45e58f77072a325c6578cfd15da2b2c6428d111a432abc1388fb11a42386a685cb171a1628ac8074d0b984e342a62ec68318ba29fe53c8a7d1cd9342e7e28f651eee0e5464b8caf19fa2c5c6548c7d15de32742b58537188e31fc6858c6518263e041338ca3141e2fa45e58cf3191226d42558ceb183a2e444b68d23196e197453f8d6715aa290c4ab8ce5206e307463087fb095529fe55388e70aee3a1475b80c11fee2a2a691cbad155e2b0456582711df6002c3418c5d18d229e453e8e1b15c239b2685cb17136a12ac6138d0b17223072685cf77072a325c6578cfd162e342c65b8aed16fe3e041338ca317d22f2c71389b5095633ac60e8d2312da2ffc0a28311192a33d42f3877f1bfe36c475b84809a17304c7c0826719462c5c4da90370cba2dec2f0807f1dae3a367468b7f1e6e00c41f78de516ce2e446928d0a9f033f147bb8395192e32742b58cf31f02315c61b8b431dba29fc6578cfd1e6e185c05e8ba09f033f147bb8395192e30dc5a18edd155e2a0c5408aa30c1e0d2c7158caf19fa29dc5ea8f8117562c5c2cb8f3b15553e067ca86171e8602f45cf4f3b95de403a61bcfc51eee0e5464b8c9d0ad633cc61b8c571e761a4c7c08a831502399a7c0cfc51eee0e5464b8caf193a15ac6798c3718ae3cec66b810f0d263eec7c08c9517e635e431f89411c0935e67e28f77072a325c64e856b19e630dc62b8f3b19ae043c3498fbb17e637647e28f77072a325c6578cfd193a15ac6798c3718ae3cec6bc8693166e31fc620801119ae043c3de834b1a323eec5568f81192a2fcc713847f14ea3684536850108663a7c7068fc514f629e47bb8395192e32742b58b17136a12ac5e78b271bee318c603861d12a2215c5bc8fa31a62314c6c98799172a1c2c76b8dce94cf2bbc5ef8ee295373f147dd899115622a6a68ecfc51eee0e5464b8c9d0ad633cc6448c771efa39d45294c379ff631ba79dcfc5195e3ddc1ca8c971f02325467e8c9d0ad633cc6448c771c463cec7df8c3715062a044f08a7f168634744d18e671c562a2c623813d0f32264463f8e8d1d9e299c6318f2d1cc63aac4a08d6b1ce934767e28b17136a347465b8cbf168630a468d8c7f1eee0e5464b8c9d0ad633cc64489e1151620bc5418a811cce1a4c5068fa31e02318c5c08fbf18ad30de7e28f77072a325c6578cfd1af23e0464a8f3b1f7e32742b58cf3191230dc4f18a531f762a2c61489911a36299c63f8ca318c62de41b88fa305da11ec7e28d551376398c7bb8395192e28345c68b17193a15ac6798c8918f631dc71189b51c5a12ac70487730a5236145af8b571ada40ac52e8c1c986f3f146238c7f186e32bc7bb8395192e3e0464a8f3b155a33f47138b17193a15ac6798c89136a12ac8078aef0ba23b8c5bb8bb917b62f7c63a8ef71b6e34c2755cf3b155a2c5c77b8bb91da2403a61bcf77072a325c6578cfd1f02325479d8c3714ce3aac7318fc51eee0e5464b8caf19fa3e0464a8b17201e174479d8c3714ce3aac5f08fbf155a28347138c9d0ad636044dd89cd1a3e408463f8c6317fa2de47ec8bd117b63ac41768ef71da235544a080c91a523824739877f16a23cac6eb8cf517ee314a6c0cfc51eee0e5464b8caf19fa3e0464a8f3b186e299c7558b1717c23efc5568c9d0ad633cc6448c7b18ee2a2c6c08fc5141a20bc58b89b5197e3c1c1768d55027a3a2c4ab8f77072a325c64e856b19e6322463b8e231c5a046c56d8d711b0a27f41b981c29b03) (ReplayFast.packedGroup 6 0x32144da8d11161237845ed900e9ad33fac6884b09962e3cdc65b8caf1fa23214584900f186f2bac70d4a6780d6299a565c76309b62c72657c4ab162e26d46988f37196e3fbc7bb8395192e32742b58cf3188e32bc5658b17136a34445e48c3715d60c846904c37962e403a657cc57201e076c5c48b171e6e32dc65784ab136a30747bb8395192e30dc6a88d691db21d7c4348d1d13f632545f4861912da0f447cb4d1d962e3cdc65b8aeb1fde311c5658abd195e389c25589b5183a2e446888f77072a325c64e856b04e2348470d8bb917962f0429a8d1d166e3b9c63f8c6307de374415183bf1b26235c64a4fad97923ec46168fac9db72f245758d209e6f3cdc4738a11186e2c5c4da84ab183a164c4ab8d4e9e6f3cdc76d84b106c63a2276dcc371db62c5c30c84ab183a26d276dcb171db612ac60e89b49db730dc2c98a11148a255c6e28edb055e3ad44f88c07186e164c5228a111d0a255c6e28edb055e12ac58b89b5172234c45bb8d111fde3ddc4f88b9706322a146238e271856314a5cbcc370b2629145088e85172e255c6e28edb055e01fc76a85e117322e4473d8e2d197627c474a89a720360a6417d80291d32382a65dccbb198639f275aca11186e29147428f370b26255c6e28eb516e2269c7168e8713862fa47264d638986358a4f8c66f13e2144273ece7d1cf208cc7a089c11e25392e6ef8b011bf93fbe58b89b5186e28347f78e4b05da3d8c70f8b17136a3fbc7b889a7186e38b479b84ab1d723a0c75c80990f323b547678e1f1d4a3f446428c13162e26d47f78f711cfa39ec5068ffb195230dc7168f37105e0a746138ceb1d12292c6d58e5d16de2dc45bb8b971eca2bac57d8425053227dc65d8dad1c5a3dc473d8cbb15d63a947bb8395192e32742b58cf3191230dc5ff83d108b6226c6ea8abf1f222a145948f32957f3f446428f77072a325c64e856b19e6322463b853509c6365c70e8abf16121c7c5488d411e163b7a6d6c66f180e36b45fa8e97154a137c7e08e0a9b5b330c7a04afb9c3e3a947e88c85162e26d47f78f711cf630dc716802906da2ffc1e88513180e32ec7c8853509c62bec70e4e839d0e270c1178e8316e2397460e4f639db632dc4ab8d3a9c972c5c4da8fef1ee2269c7168f371d52392c7434f9195d6387c7528fd1190a3dc473e8ffb1eee0e5461b8ee717ea3e443688ab313822a946354f919ab601ac7c84e1f962e26d461b84ab0c323072752cb17136a3fbc7b889a7186e38b479b84ab1a623a9475c8e1f1d0e20bc7b186191d12176c6d64f63962e26d47f784ab1a62269c752882f1d723dc47b185db1b5b151416a8dac9ec72c5c4da8c371e6e3d8c7444e1f962e26d47f789a71d4a3ae42558f71186e270c48b822f1d062dc472e8c1c954b38b44d38f77072a325c64e856b19e6322463b8e231b0a2f4c5e88f331f12315a4d3cf77072a325c64e856b19e632244e789a69c3b38745528e1e9d4b12ac58b89b51a622e147b88a0d186e38b479b8ea51afe3c244178e891d0e292c5c889e71d0934767bb8395192e32742b58cf3191231dc68e4f7197d22c5c7bb8395192e32742b58cf319123dc44d3847b141a26d461b8e2d1e6e3fbc7548f091e0e277c5b781051cad3a9658b89b5095634c47528faa9ee32c5c4da8fef08f62fa45068b17136a30dc2558f091ee23072725cc371e6e245c1178e4a9a172f447d64feb979a3ec263ec3211572365a709ca111c25311e7bb8395192e37a476e8c469d3338b479b80ef00fa3a626a3cbe70a6e351a759cfc51d653d4e7e28f529ad73f146b54f679f8a3d9a641cfc519053b767e28edc9bd33f146f4501f9f8a407a7efcfc51fbd33be7e28cee9abb3f146ae4fbb9f8a3eea7dacfc51f693ebe7e28fae9d7f3f1475f4aa39f8a2a8a60dcfc5183532767e28c9c9c733f1471c4e6f9f8a39ba765cfc51d952b767e28adc9c573f147154f6598fa3d925cecfc5173936267e28d889ccf3f147334cdf9f8a337a65ecfc51979311e63f8a53188d34767f58d1c9acf3ca473649fb962e1f448074dcf9042373a7f2c8d71dcd3e060a28aed04e2368a7e8cb171fa226d261bcfc51eee0e5464b8c371f023f947e289fb162e12ac4da8c1d1ace3e046858d1d1eee0e5464b8c9d0ad633cc64d89fb162e26d468884a1095630746b38f811a1634747bb8395192e32bc67e8bc919ca3cec6988b8b12da02146ff8ed71d1e32dc5768d23201d326e62b8b87193635a476c8e8f10d232dc6428d3117222d827f2cde91dba366e63f8d6594a63dfa4fdcfc5162e12ac4da8c1d1a223ddc1ca8c97195e33f47138c9d0ad633cc4fd8c571792359465b8a4306c63cec6cd85e111ce3f947e28f6509562c5c4da8c1d19523ddc1ca8c97195e33f46888c9d0ad633cc4fd8c571792359465b8e2d1d26343c74a836314863e046858d1d186e389c6448f371d0a30240608a8b1f06278c5348eb319ea29d432c8f8518fa2c5c515900e9fcb3f947424d9b9f8a12ac58b89b5183a3ddc1ca8c97195e33f46888c9d0ad633cc4fd8c571792359465b8363148628446b389571b753cee7b28aaf15822c5c65489b509562ddc5c88b971a6231f479d8aef18ba3ec27c2caef00d62f7c7c28d9a9d1f0d8c5218a1100fe255c6dd49fb9f8a3d9458b8ca9095626d460e8d111ace3e046858d1d1eee)) (q (ReplayFast.packedGroup 6 0x322457c8e510d6a2fa46ab87c3207d3be666d901b1d8a3cdc1ca8c97193a15ac6798c8915f2394435a8ef90f6214dc6418be90c2e389c5288d931aae1f0c507903e9df3336c80d8ac11d322ab45e78bab1e6e0e5464b8af715e23be429b8693188239b453c8ba31c5e3d9c5378cfd15da33647e1503f9fee2a2a629cb7f1bfd2f4e3fd86b5062a27e2597cac1155a2f3c5d58af715e62bc4124823f1b2209641f18cd71cda20a45974cdb95f239444998ed91f4628345568bcf0ff63aa466d824917a6314c3e1849904b240fc7838cd7138e07240bf8c0d18c23f0a5e9caf91ca224cc76c8ea9141a2f3c79b8395192e32742b58cf3191209245e98c5299b73cdc1ca8c97193a15ac6318c7f19b52f4e12c83e319ae350c7dd8faf14a1314e79b8395192e32742b58cf319122be4728893315ee2bcc6c88a8b17e208bc7834cdb9a3630a48094cd995f224e47a24ed995f23b6466c8fc29fc72be43e58fe29db3305457c8ed919b6314c5e98f9917323fd45994c5395f239ec80b4f9997a63cdc1ca8e271d32325c67e8bf915f2394406a8af315e2002c4c68c6919323e645a38de119ea301c0268c0d18a6311410e8dcc97333cdc1ca8c971ebe2e646a34b339e6e0e5464b8de91f3a2cca66dce991e6e0e5464b8ed919fa2bb460a8af9179e336c5598af315e207246f0869119ae31a46fd4cdb9cf6405a6fdc9c7103e386a76cccdf1b353e7657c8e51028e3c82762caf91d8a405c1bd8e7b15f23b1480b85e71f3932f657c859b0cce3b527cecaf91d8a405c5d28e991e6e0e5464b8e51069a352c7ce8dff197a389c67e8ed91d323cdc1ca8c9715f23b1480b8e51069a352c7ce8dff197a33f47a28fc315da37ec5fc8c6919b62be476290171f3a317c7284ed9907e02dc57a816b18a5336e5ff8f9b18892bd65788af51db2336a7cecaf91f3937ee57c8ec5202e39441a68f37181a37ec57c8ec5202e2e945fc8f37072a325c64e8e5112662bdc5788ad915aa20fc2298ec716322eac5e78bbf1b362b046998c39170a28345f48f089bf737ec603816b1cf6352c05b8c531c4e32f47ce8dfe9bf72e9474c8bf91e6e0e5464b8af115ea2b5466d8dfb091a2f5c67e82f7184a31645514f9d97223e7460e4cbd99be313c63f8b851a8e32f273dcaf91cf536e679b8395192e32742b58af715e6318c6328db89d8b2bc45e9813515e62fe45d28ec5168e2be46fe8c0d01223d147e14ec595e22bd456a869109c63b146198cdb1bf612345eb4e9997f23cdc1ca8af91d322eec80b8d9b19be32ec7138c0d1d0d32ee57c8bbb202e2f4c74c83d117f23cdc1ca8c97193a15ac6798c891ca21fec57b8af315e2337c7138d93174a04d465d8af91776405c5e98bf91ca21fec5798af1174a04d473e8ef3168e30540488fc6997739f47798b4718ae072460a8bab1f86291465d8dc31a6628745608e351f5e2e741338a509b3728046278b431b353bce5788af50d22138c7d78c331cca336c6fd83051de5315e79b8395192e32742b58cf318ad3a1e6c98ba51cfb2f4c5798af115ea2b5409a8dfd0d22138c7628c3319b637ec1828bd697772be4728834d1fe6179c60e8c1f06f62eea74cc8c30a062be472883d101aa3a6457c8f6d1ca13a6674c87ab1b91382e4538c1e9d333cdc1ca8c971de332742b58cf3191231dc7118c7b1de1406e79b8395192e37a476e8c7f2025269e5488db5199229447968a8313453a566698be114a232b47444fc79f8e3f0a65dcaf91ca21fec5228a1b205e370c52f8fe3838e3b5261ccaf9202e30e47f14e2d98c637a41db8fd89cf7229c4b68ed4973332742b590089dab307c60e4c2b872a325c6f44a859fde24cc68a8b111afe307a5cbcc9d0ad53a1657c8c2293b72bb43178d96936b276c4da4b6396c626d27f1cfe3136940fe81f89b49e8b3d144da4d8b9b1626d280bd017136940de81b89b49feb3fd44da4cd999b226d26a6cd4d136933c667889b4983b30744da49f199e226d2698cd3113692d065a089b49f9f01f47e74eb597823d7a6e7cb951b9d3a265c28a191e1129962da902597224092719cbab156a38ca4dac679136932ae6558a64985b185c5284b37937a226c6e04f9780d63b9a4f7c9ef1e1127ee5e981351bbd3bc66c28f531de127be4f78f009a3b35644d14ed9891a37ea54eca9d1df52c2668d8c291acb2d0c6b24f5f955e3d7a666c23f1999344656f8c5c990b26f41238d349ad33fbc4998cd09e073fbc0a38a0b1e05402663f8fef028e33cc8044f519fde051c5058b891e0529667f78933141a2e0c4728e4914b23c225eccbc7021a37826c7cfef028e282c6c7500ba016187409a8bd89cd70b541a6863100622dfc6928b671bc92e765448a87173929be5378a6b1cd53cfe79b8f511e7d276e60989d313b2276c77082a316613dde7bf8f77028e35443188bc11792327c6468afd168a3df42b5803107de2b2c60d8cb31faa2cb27e8cbc91f2a0d7c77d4caf970a007460c4f3795aa293a4edcb4116aa276a7c7cf771eba3ea47c78b10962f346c61490129b6b2a245438db4988f12a42588c60a02b293c56a8f3f16c63d747d490151a29293e527900e95ff19a4527900e9fb33fbc4998fd896f32de40e78afe9fdf3fbc6238b171e6e32dc6578fd1136a35a46578bcd131a32640058c69162e3cdc65b8abd1fa2) (ReplayFast.packedGroup 6 0x3fd47cd4d659a3630a46b24ff595f239444998ff5204d3e6e79b8395192e3b6464e856b19e6322463b8ad09fbf3f7c7cd8acb1e6e0e5464b8cfd162e340464e856b19e62be4728814715ee2bcc7e98b1718fe2cd479b8395192e340464e856b19e6322457c8e510c62083c66e80ef1ad53f4e64f9009170e3f4c781823f178200ec0ed8beb1b223f0c65a8aed028a35346954b1795823b6479b8395192e32742b58cf319122be47288631028e2bdc5788b171aae3b6479b8395192e32742b58cf3191231dc7c48f37072a325c64e856b19e632245a98fdf192a3e746258a8a9f1339d459880bd15212c5e7998ef119ba366c58b8f8919be31fc64f8c9517562f246258b5d16ca38dc68c8db90ec63eca625cf37072a325c64e856b19e62be4728820f189631fc64f8fd711d634f2625cd571a36312c61480bd15213f5e79b8395192e32742b58af917162df480b8c631fae3f0c49c8f449fbf355c66f8fdf189e2a4463f80bd18952b2e79b8395192e32742b58cf3191233745658ed91e6e0e5464b8c9d0ad633cc6448af91ca2320c5658d571db23cdc1ca8c97193a15ac6798c8918ee391457c8e5113c6355c79b8395192e324464a8f671fbe02f45484e459cea2cc405e8a9099073ccc7788c83033632541b987ab05963912565cf37072a325c64e856b19e6322466e8d0115963cdc1ca8c97193a15ac6798d8f1f3631fc5f28c9e95973b6479b8395192e32742b58cf319122be47288631028e083c7998ef1162e3e2463f8c9f166a25fc6b58acb147a27b2680cd571db23cdc1ca8c97193a15ac6798c8918ee39d459880bd15213e6e6ab8d1b189630a405e8a90966f0fbc5654be59aae3b6479b8395192e32742b58cf3191231dc57c8e51041e2cd45f28e75166202f45484be596a603bc59d4b3597923cdc1ca8c97193a15ac6318db904920964776ccd71f29355e79b8395192e32742b58cf319123b646ab8f329ca7287c50786b51b82382472487731dda394a6abcb1717d2283c6ab89b918fe313c66f8e271e6e0e5464b8c9d0ad633cc57c8e5112661ad457b8af11b822cd47048bff193e1dfc4528bab155a33d45f28de915822f2459b8cfd0f86197464a8fc315da142c7cd82d70a6a2efc5378d00966f2be47288a0f0d6a2cda6abcd571e6e0e5464b8c9d0ad633cc6448af91ca21ad47788cdd141e32e26abcd5717c63b6479b8395192e32742b58cf319122be472889330c62051c10786b516c62bdc57889e309fa2c5c63f8c4f19be334457c8e510d6a408a668cef11f1233446b88d6b193e406c4de8c6317562f245608cfd04923a6c7598e37174e40626abcd571c4e337c5008c309aaf3b6479b8395192e32742b58cf319122be4728820f0d6a364c6ab8f3316aa3bc44d78af91ca2051c6af8b7517922f3462b9017142a076c7824d5f9aae3cdc1ca8d9317e63bc458b8c7f1db23cdc1ca8c97193a15ac6798c891e66366c66f8b5517c62be47288147041e1ad45b18a0f1f1214a465c8c5719ba2eac4f184fd03362cec7048d5f18c626f43a68cfd1d66325412490191c4a3e524d7d01b14322e0c2ba8e0f033626bc6a28a8a9de33cdc1ca8c971de1355e79b83951b262be47288f37072a325c4dc8c9d0ad633cc64486b51aae35245454b7994322de2712cbd515f22a4c8004b5b96b626e47124ed99db2346c61490129db33b6479b8395192e31fc6278cdf192a389c64e856b15f22bc45e28bab179e25045978c631fc6338480b8c391bd22b0429b8cbd1f86142c77b86931ace29e45d18ba51cd2364c5378aed19fa39ec5bf8af91ca20d348148c1d183e24446e74bc59e6e0e5464b8c7f193a15ac6798c9f2012282c76c8f37072a325c6278cdf192a2be47288147178a2ccc5f58ea31e323d445a3800719fe3d7c6a6803b1f853a8e5998f37072a325c6f48af917d639440a38f8a997b2be47288cbd1d46290c60e8c1f0c7239aa751ccbd15f239443fd8f7298732be4728893318723e8a7f1cf37072a325c57c8e5112662ad455c8de91f863f8c7d14b2f9db23cdc1ca8c97189e337c64a8b2f155a3382597cf37072a325c64e856b19e6322457c8e511266405c73d8b2f1bd228345c289ef163e2a2a670c941179e2bcc578861d104e37f46708ef6968f282c57c8e51028e2bcc5788f191ea2303480b861d1bf92cce57c8e51028e2ccc5e28ed91e6e0e5464b8c4f19be325464e856b19e6322457c8af315e218745a38bc515ee2bcc0038ea31b2208fc79b8395192e2fc45058af91ca224cc6f48b8117d23bfa5a3cb471bfa02446068fc31a8e37a46c582670a6e30b2599cd51202d351e5058af91ca2051c5c08d629db33b646a38b331db2315c57c8e51028e2e045264d479db23cdc1ca8c97193a15ac6798d471f3a327a76cced91d323cdc1ca8c97193a15ac6798c8915f239443fd8af715e22eac5e78aad19b6406c5608537190633f45318ef91cda29e47338a6f04ce28245768a511f86283c49c83151b853be679b8395192e32742b58cdb20362cbc77c853717562f3c5608a631efe31fc631903f1d8a320c7138d9306be2ab476c8af91ca20d34349868319b2323c77d8fc3181a35342818b9518a5298e5d18faf14c540fe3d88f37072a336c80d8537192e32742b58cf3191229445078f37072a3b146418e271b26325c64e856b19e6)))) (q (q (q (ReplayFast.packedGroup 6 0x39445bc4b5b96b63fba5e9cbd31fdd3a567288e94950b355c542502f9c1e40ba4f7ce5113dd400e76c90029f5739447d54c859db232127e7cfcf1fdd32e676c8cb8988f383c6234e6b9cd63fba709ce0f1c253e3e6ab8f8e9f4739447d14d879e6e361a75dcd571d753e2e7c58b58992739446494e079e6e381a4d8c9b11ee9342679b8d089aff39446bf4ea99ca23aa280ecd57203940a68148fee958b2b147f74d3b9c1e34ea813ce51204d2be657c8de29adf315c6b74b3b9fde136c5be820f0c622cec5b28de2a077355c81d4db39f8a36ca6f9ce0f1be52a9e7078aa6990332047f74d839e6e360a4d9cd5d1b3626ca59eced9167940366ab900c9fd33cdc7f4501f9aae407a4fcced91c1e27e26a9ce511aa53c8679b8f209e1b35747864c0b9ca2302a811ced920452b2676c8ac89b5f3b646d74c35986a3fba7e4ced91f9133e667c8fee976b3cdc5da4fb395f23eca69aced91a692b0e6ab8ac296d72dac7f74a4d9e6e29325a5cb4b1fdd3b067608fee992332447f74f599c1e3d6254ccd5715312b1e5638fee9fef3b647fb50079ca2401a7adcf5b1fdd3f2e76c8fca9fe73fcc7f74ea79d4e3fba7eacfd51fdd3b5676a8e28939335744e44fdd9ca23f72611cd5718453cf64d88f3c9c8339047f74f6d9eda3fba793cf271fdd3da67b48fee9c9339247f74d939b26389a653ce51194d33f667e8c309a0b34146184e3b9aae38ea71fcd571c7d38f66ab8e3c9ce3355c7384e399aae38e2737cd571cdd3b2e6ab8eca95bb355c56e4e5f9cbe3fba6a8cf371aa1349657c8d2499eb33d47134c95992a30c268acd571a293dce7078f729a7b357469e4e599cb23fba588cd57162134de6ae8d3698b73b6462d4a399e6e28e260cc9b118312c7e7288b1e9a9f383c6a74d7b9c1e35ea6b9cc571ae531be79b8c6e963b2be458e4f1b9e6e3c6a78bcf371e2d2ce67288b38989339446244f099ca23c22783ce511e0d382676c8e089e0b3cdc7824e019aba38026ffc9b11bfd3c067288f009afb2be46be4d4b9362352a6f2c9b11bc9375e6ae8dd69bab35746ea4dd39f16374a6e8c9b11ba137366cd8dcc9b97366c6e54dc99b3637226e2ce0f1b89370e7078dc293cf3b540144dc19db237026decd9b1b7931867078c609b77383c6dd4c799c1e31e26d8ced91b61358e79b8a110076358a4f4ce511fde27a44f38f071e12044c5b54e6d9ca228048134bbf9e723e9a57bce0f14220e3c3e58dba966b39445c28a0d17d23c22532cfef14ca337268fcd5715d639ba5a6cd5704e238fa59bcaf900622cda52fce0f1b86297c63c4a1f8cd2356a4dfc9b1172a10d41bd8dd09c6338c47f74e279c4e30c2500cd5715861d5465b4cdf807632da62acd5718aa32a2729c9391e8940966ab8fef182a32dc81d902518453bfe7288eff1e0e2e1428389f096bf177c7f78b5313722d7c7294c319862337c5004b579db23fbc5ab89bf1c822d7c50f86cd1c92283c6e08b4d1c1133be5148f6495e3355c5888ca89b7f366c26f8dbe9e73274c4ec8f3894ab295480a4cab9362179c1bd8d4a995f26c45c88cae9d13394424c8e8895773fbc55d8cfc95af2b5c7f74ff59c1e355c49c8c4706c6403c62acd1b1a2934fe7078d3e98532bac7f78b57137e25cc5ed8e1b0a6a3b9c5fa8e409a373a1460f4d659aae002c6b28e3a9b1f2a0c5408e669de31dac6c84eef94f23bbc5418e6693630d347f74e0f8ff63fba76ac8cb1fdd3e2e1418fee98af10447f74d9b81aa3fba728c9331fdd2be63188fee9e6f051c7f74d5d841e3fba76cc6b51fdd37de53c8a7b1bed35962f48fb098872adc5e8882718863bdc5368e670d25355e6ab8d651db22d446ae8f37072a325c64e8af91ca2051c1078d9b18ae34cc5c388e51f163b5470789b11de13b566b28ed9137e3b526abcd5d1aca27846ab8f37072a325c64e856b19e6363c64f8afd1a3630a40958a909b1f363c76ccf37072a325c64e8ed918aa2be472881471aba15ac6798e731a36327c6448d65194234cc6ab8c771cea2a444f0812b1ef932865c08a131471357679b8395192e32746ae8ca11fea34cc6cd4ed596a22be472889331da9328676c8f37072a325c64e856b19e632247994ed591ca2e0c5068a5919423b526aecd6513c2355c76c8f37072a325c64e856b19e6322463b8af91ca235746558c7f189e337c67e8fcf1cea3df40958a909abb3cdc1ca8d5d1aca2bc46778e271b26278464b8c9d0ad633cc6448ed91efa2d444e68d1f18fe2be4728820f00fa03d459a8dd695e3355c79b8395192e32742b58cf3191231dc711812b134d35766b28d571aba355c5788af714f235944f089cf1aae3cdc1ca8c97193a15ac6798c8918ee388c5df8d6513c23b6479b8395192e32742b58cf3191239b457b8b5d1e6e0e5464b8fd717923cdc1ca8c9715f2301c4758c9508fe18fc1468085202e209c621850117d93f5e7eb8af91ca2083c5f48dd69cdb04ac7be4bbf94a2356454489a295e331fc6554d5d99de04ac6ae4b359e6e0e5464b8fd796fa3f5c59a8c9495ef2f245608bab1aca278476c8f37072a325c64e856b19e6322457c8e51041e2bdc5788bbf1cda114c1f18af5180e36e47ef812b1efa2d445be807d1bad3f7e6ab8f37072a325c64e856b19e6322463b8e23134d35966b28fdf1e6e0e5464b8c7f1bd2) (ReplayFast.packedGroup 6 0x34d45588f3519963d745fc8c0d12723aec80e8a4f15a62f6c68f89c7103e386c29a88511cc232646b98dde9383330c5d64c0392e62f445ed8e9717ea36f24e4cc771c4631ec4e889c91b0935ce60389cd191231dc7118c7b13a236147eb8bad026a3ccc4e4cfcf19ba03bc4e449cd96122eb44e68ebb1ae62a3c7eb8c911e42300c64f8a4f12e62bd463f8bdb175a35cc7ae8d15151e24e44e084df0dd235ec5228c1718c2370c1878a3b1436315460f8dbf1bd240a46038cb11c963ef434849cd9fae3aa45848fd71e42327c5d68c91180627345278ab91c1e26846448c771c46347c4e38ef71ce6207c3d88c291a6a3d7c5454d1f8d26347c73b49cd95a6293a739cc7715a239d473989cd14a632ca7ebcf3f175a0dec6448f35151e179c6868c5505aa3f5a4e8c9d113ae337276ac7ab1b97373420e8dca975b3b545d64f0194222e1407d8f0102fe36ea778cd5316892f1e32f8bd9178e194c5d98ef0975b31fc6278c17149e2eb47bd8aad1fbe2bac1908a4d1e7e3cdc5e182491f7e1a4c1a58c411a32380c63f8f7b149e3f7c1908f371f7e31c416b834b1a32310434982491786293479f8aeb155a2eb460b8a67137e293c7bd8fdf06423cdc7df8c7114ce0d2c68c8c410d2609245e18a4d1e7e2bac5568bad141a2e1421b8ce31f56364c5f88c11195526fe6f48c97196226fc6088653202926fe79f843506f626fc6a58b6d182a2d0470d8f5d04e2382c68a4e0399fa306c64b8d331c0628345568bf11b223d82701cc11086e32aa6c8cc151f5530465938c11016e36447018b21175e14945378d8f1c5d3cde63f8c17149a3cfc2f38f37182a3cf46318ebd13553cde63f8a4d1e7e179c60b8f4706f63dec5278fdf06422bac5568bf9189e40541388e1b0a6a3af44d58f3718c63b9c1f78b771ba13af66a98caf168a3ea46448bbe9f4f0fbc4df4f4798fe2e145bf89ab18c529365268fde99c72e5421a8c189fbf305c7ef8ce31f423d1c6448fa69ef72c2460b8f21193e3e846718b091e42327c60b8fa1141a293479f8b85086e2fa47844a4d98fe2c245278c17189e38a47548a4d149e2f6c7548e2915d6277460b8ab317f22f447bd8ebd1c523e846798d530ad62d1460d8fbf189a366a75ecc891d7a293c7bd8c971d5238a45758c171566317463f8bd1149e2f6c7548e2915d62acc7df8ef517d6207c70d8c2910a22a2c64c89d9202a37844d588351822318c590876303622c7275ece771dea140440f8e1b05ae14d442881e91f6a3b9c75e8c9918761eac5fa90151bbe37845858835180e3c746e48bff0892384458a4a4d949a2c245ed853510a232647908c9f1f42354c5a28bd91ce129366cd8c1b0ad634cc6798c9f170229326b2c10518a939de5598c5d98e2310416b8c5c9ef731fc4b98c17193a37a467e856b1aa6318c7df8c7105ae366c671cebb140224e44ab84a918c134461f78d4a95c32b846884a03993a15ac6798c8918ed37be4e98def14060e547ae8a8f045e2b0c5068e489407388c63b8c8919e615ac64b8c9c9c933c247838b6f16da041462a80c11c92280c72c4def9c4637bc67189e11ef6388c63b8c8919e615ac60d8fcf0a6e39da6f7cfa1191231da671ce2319c63e84679856b1bde388c5278c7715de305c6c485d11aca274c6a88c8d1792008c7688ebb158e3ea26b2cf3f179a2f6c57f8eeb1ac937be1ca8c971939338e6448c769da32bbc7ae900d1a4240525cbcb9719112b7652c8ed115b929ae6458a9094db29b45358ce29bef37dc7154cc7928234b46638deea0032b048004c7f98fe2c225cbcb9719e534964c58e009f8b287432e8fc495eb12c457a4f598b2628444ab8d4f148a164c7ac4d4f9a9e3152817ca1112ae40ba62ecb4d1c353d7e5078ac898f3007462a4fdf951e3f7c75d4aab975a2bbc5554bc1996e2c447f98c22982f305c5278aeb1a3a2f247078ed91a42405268ecc171db22c2468e8c8d193e3cd45478a4f157a2d145e08bcd18f12f0679f85e706f6295a55ecaeb157a2b045e08f5f0d0631747388ae11a41295e5bf83ef0062352c6e88a5716ce349462a4c79982e293c7148aeb1db2348480a4f9b8f8a138c6ef8de10ea633da543c23f0b7a388268ec5231a112a265538fa89a6b34d45448a871a39305e60b8f9b1d7534d65288a831502347276aca2b149d3e3e5f68f8e9e2f3cd478b8c8c9e9f14a46d84c179d7612a460b84a91e9e2fa459e4c17982e3d3e5f48f4f11d63b5260bca11095224e460b8d351406255c63c4acb9f5e2e744f54f9b951e3f7e49c84a91b72290c62a8545188d36e65088f591b862bd61b18c5498af12a481b8dc29f9b17a45b14d7b948a28446bd8dc318aa315c7e64bed97b631727ebc8a71a9534f65a98b8b077e34f2793ca031e4d389e2b58cf3191138a625b8a4e9b373aa425b8aed1566386c13890149d531d3c80a49d993b23d745618ea8a017001c0ec8bdb096e2bac8058ee29f8b26e44408dc09bc7255c31c8c609b47198c6d14fe597be3f927bac37b0bce32ac51e8dcc96b31f445274ed9a01a021c5b18f5c9c1f0c845274d57810e39c27e5c7431f9529660118a4e938735a466e89c316a229627f7cf3f150a00747424e51838e1f2c62a4f379a6626ac6f48c1b1b12318c03583ef137e32c2618cfa11f462d1255dcabb1861328679b8ca096f3)) (q (ReplayFast.packedGroup 6 0x3ba2542cb0918fe40b460d8c4f18d63cfc5278d510ad633cc64f8a611a66322478b8d0516b22bac5598ea91c36365c138840d150a3d7421b8e891e7140b65848f1718d63cfc5278d51205a298464f8cf30ad636245ac8c9d15d63aa459a82d70a6a33fc6698be11fca32c480a8fb117962fa47bb4b3596123c5c6358f3f149e35448168a61193e33cc2b58d8916b22bac5598ea91c3609c480a4a61949e2bac75483211792348480a502d98fe2c246358f3f149e35445598ea9189e3c5c8168a6118d63cfc21b8b3494c334cc7d08d891912327c5ac8ab91dd334b4739502d961231ac79f8d51205a293c5758ab31d520c847748c7105ae298470d4ee998fe293c1908c6b1e7e2e2c5f38aeb15663aa478b8fbf1dd2207c4e18e1b193a362416b853519a62f847f28cb1172a0a8c4da8c191eba3fbc7d089ab1912318c59b8a8b17d23f52774ca4f06423efc5758ab31d523c5c77a8c6717723ba463f8ab3149e0c846338fbf19d231ac79f8c4f1e2e30c46448c771afe388c69989ab1b12318c31f8b37134e32e466e4ee99dd2270c64e8d8911ae160c6588d971eda3ed2774caeb15663ba44288b4d1c3540b664f8fa1086e409a7dacfb505ad270e63f8c4f0ad634cc6798c631ad232247ec8b1d91ca2a2a618cfa1170a3efc5a28c3112fe0cf41b88fb3163a2d943b48e009aff3cd45478d7f13863152635cb091c522acc7548c6b205a293c5758a8d14a209c480a4a519c360b5c5288c711de23a5c64f900918de26aa546cc7f161231ac5278a2b1c523aa46278f171b1215ac6998cf3151a31bc64f4a5197b6214464c8bd9202940b65698a4e98f331e47994c6b949e2f347148ea915d6348480a4ef19de23e82530c27120292ae655c8aeb064231c462082d7169a386a74bce9717a22f6c55c8aeb1f7e3bdc530816d1dcd3a5e5e88bdb15722bac6ef8e9718d61a442c1902c951b31fc4ee8f171b12347c2b58fbf1aa6318a7e6cce918fb29142c987551a7628cc6e14f399e722a42674cc7f149e284475d8aeb16da33a463e853505ae281c7e68321189e3c5c7df8a0d141e37a469989ab1f4236246318c89151a3f947398cb119a62f84528863f1dee2ee45e88ee71e7e2fd459b82a3172a3e2c54549a58bbe2a2a674cc7f140e284475d8c4f1e2e33a44d28a0d141e34cc7d08d891912103463b8e231a6933a65278aeb06422db416b8e1b04e240527e6caeb064231c462082d7169a386a5b6cea91d7628447548ebb182a2db254cca2515323f347ae499f989e31fa4d0c9cf193a15aa4e7c9d519e632224eac9d5139e33724d2c9a513423ed26f7cdef133d27464e88cf319113d4e7a98ce896db2db45198d3a944b289464e856b19e632245df8ea91d763cfc5b38d10944b289479f8d111d523aec5218fa89a233aa475d8c151ee52d9e5218fa89ac72e246b14a259e7e30547548ebb0c7228946588c971e2e28445b38cf30ad636246888f1719e615ac6c48c151d523aec31c8a25196235447b98a4f14122f7c46b8a31191a2efa688cb451a223fa4603866516422efc6468a5916da306c1468df31d523aec60a8f7296cf32245df4de587de37945b38d7c9be73aa475d8639182a28245278df31bc63f9458a8bff05ca379a5b6ca450b26370a518cbc300462ab41248a311fe1374e32e8de2944b28845128b951042374c5b68dfe9d533aa479f8ed9203a3e845c28c15141a2fa4784501da03a32245df501da02a31fc78b8ed9189e30547ae901d1a1a2acc7eb8d1d1a66362460d8aed16b23e0429a8fe5149d347679f8b85141a2fa47844fd79612305476c8f5d203a34347eb8aed15663cfc68a8f17182e32746c48cb116b2051468e8f3f10422e545c28c189a3b3e8468e8b891e8e327c7df869318e20b5c6d98a55183d34764108b951831305e63f8c4f1a662e145068be91e113f5e63f8f3f189e33f460d8cb11a662e544108b85183134367ae901d1e7e34347d449e58d9a1d0c5454c799f9e33727cbcbdf1f2d3c5e78b8c79151e31544f28fd7182e34747d08a0d020a2fa47834c799e2e31e47eb8cf30ad632744f28bad205232c45ee90151f6e3aec7148cab182e3474665885119322f6461849e59e2e3d747eb8c171a3a2b0c7d04ccb98f23edc75d8e2919562eb4665827113c931e65478fd7182e34747d08f3f18f22eb479f8fd7182e34747d08b85194e35445068c8d13de2992653ca8f1e7e3f5c60b8d1d1f422e146538c5498f3060463c4cab951e3d747db8ebb175a305480e8f3f1a1a315416a8caa9e2f3f5c60b8d1d1f423cd46508c8c9f6f2c247eb8c171a3a3e845d68939148a1ba47db8a5f1b86071c62a8a8f1e2e3cd45c08c8c982f293c60b89cd1e7e3f5c5d68fa106f6179c21b8dcb147a352a4e6cfd7175a305c7d089cd157225cc5e88bad1d5227044e38aeb17b62b4c7eb8cf30ad6327464b8fbf14c23b9c5fa881f1c36214464c8de11bbe1d4c6038b2102a20f446e449cd9d7624e452286e914361d546e14a618a6a29847cd49c195a6347a7ebcfd7180e27044e68c8918ee388c63d89d11b0a2eb43d58dca9faf2c244e08fd71e42327c5e88c8918ee388c4e68c7b175a27446c28c851a6a2ac479a8ccb1eba293c3d58d3f1d7640746358bff180527065848fd71e42327c5e889c1191231dc71189cd18f62eb44e88d85190a) (ReplayFast.packedGroup 6 0x3cfc6a88c6b16b205145768f5d144a365c5848fbd193e33cc2b58c9d191a31ac2e88f3516b205145768f5d1e7e0b5c29a88511f2e33046588ded177e3ea47d08b5918d6174457685351dce2ee47684fa19f4200746578e9505460c047394d979566365a79acb0916b23d7479f8fbd149e3cd45ba8b851712327c7688fa09e6b301c7ae8f3f1f7a3cd45278c6b0ba22d640a28aed1eba289479f81db1ba22ddc77385351b2e281c7824dd19eba3cfc0ed8c071ba228fc78d4f35991a3cd46358a4f0ba22d640a28aed1eba28945bb8ee70a6a2acc6cb4f35983225b479a8fa89ebb2c2463f8f171eba313c5478d331b1231ac57f8a4f1ab614d47de8fa1193e366c5da8eba951f31ac5478ebb15da2a645e68e291a424052547cb091f7a3c5c5478d890ad633cc5da8c9e951f2a3c57f8a991452277452789d997b63e6a547caff18d6356c5274f9b8d062f3475a8feb1f353d767ae8fbd191a2e045098a389ebb2efc7ae8ac3151e28344ec8a8b045e392281bcd69163a3f7260bc42b076e2a2a52cc4fd151539ae2cd8e6a9f7b3ef46358f17155a296460b8c9d1b1240dc7d08c89177e2a3c4d58a7518ce18fc23f8c7118820b5c0088ea91b423aec04e8a111b722c542fd8af4935731fc7de90371f42322463b8e231356273c4e88f17182e362452c8aad1a6a2d5c5078fbd206e3e846448bbf151e3c5c60b8d8914b23efc63882d71d523aec32e8db915e92d5e6318b571dd2283c7de90371f4232245df8a8f1e2e305c6c48c7105ae3aa475d865d1b722bd25abcc771c46220459d8d8520462d5c5454b3b941e32e44bf8b3b15153f16440865d1f8a3d3c6c24db994863ea257acaf51b7228cc6e250379e2e305c6c48a5918d628344ec8d53206e32245a28fbf0d260d2c6388c411a320b5c0088a011d52409c75d8d8f1f763b8459c8fbb1b1e409c5e18249155a274c4f58ad1128230bc5108a230cba12644f34c2f985e2a4259cca8f16722b4462889411eb62a4432e84991e0e05fc0828d4e9eb72f0c1248aad185f30bc5368433164e399a81bc9d91e2e305c6c48c6b206e31c416b8a011d523aec5df8a8f16722a2a81bcf17182e362452c8aad1dd2409c5df8ac31eb93aa66358ea91fcd280660a8fe71401305e63f8a591f7a31ac627856b1a6633cc4ec8d531912318c7df8c7105ae305c79f90371eba2a3c5618a8b16723aec6cd8a4e9673283459c822f16de3c1c7ad8d64a06f15ac6798c89177d305e63f8fbd189e34cc21b8c1694b331fc7de8c4f1e2e296481b8d891e7e15ac6998b1f19e627646448a8a98cf2a7c6358aad1f7a18fc77b8c6715362ee444e8add149e113457785d11dc6334c70649d598ee388c4ea8d35137a226c7e58c78953b3eec3418a9c98b7275463b8e2318b529fe6c78a7e9f7b3ef47348a990d26335c0058feb1ce139a67de903717922ad454c8ac118d63bd4527835f15de2fb477d4a7f94de29fc734503792e6293a7deca4f1e7e2f2455a8ac11e2e3ef4606832114b23aec6c4856b15c231fc79f8a991d6a3bec6318bf116fe00c481b8de49f7b2f2454c8f171f7a293c5e48a9918d63b4475d8aa71f1e002c7d78b9d1f522d8c7ab4f8f97922a647d890149f7b36242b58cf319123ef46358a4f15de2f2455a8a991582002c66b8c691dea2efc40f8f8f1c363aea7decfb120292d8e5e48ab516c6335c7de8faf173a34b44da8cb096c7002c7d88b629da331ac5778a991a422d8c7684c6b9e2e31ac75d8c1b1b1234142b58a4519e632247098b0918fe324c67f8f17183636242b58cf3193e2f245d58c89192a325c6828a99155e2b045b68a2b149d2db64ee8a4f17b625cc6668b6d18c601840038ddf1bc2301c3a98cf716423fac005868319ae359c77b8d8f1f762d7421e8f7d16fa3492709cf3f1c262efc5474c1b983628ac5274c1b99262a645578c1b1fa2001c03089a51e7e2f3457f8ccd17562b044ee8a4f17b6377c6f0861d0c9614fc67b8feb00161a0c4c68faf1752359a60dcb0919fe31ac75d8c9f19e615ac60d8a891eb22a3a544ccff191a3cd24d2cb0919fe31ac75d8639134a324c54c8c6b1d762f2452c8a89191233cc2b58c1b148a384c5478a21144e35bc5658cd700163ec471d4acb97922abc7f88ef706be18fc77d8a911596002a544cc6b1d762efc54449a5993e33cc2b58c1b0b2640ba649cc7f18d63aec6498a451836313c6998a43142226946358ebb1926291460d856b19e632245df49a5951e394462a810517d23c1a649cc7f189e3c5c6498c6b1d7628444d28c7d1355324e6828cfd183615ac6998cf31912324c5848c7f1e023cfc67f8cf3193e32246358ebb1ca23e8c631902715ee18747994af798d63aec7808f3f14b22f447df8af719ae1a446548d151ca23ee47cf8c9699272efc5474af79ca2284457b8dbb1b7231540bf8c931ed2169c7834f9f98d63aec7cf8957146a2f6c6fe8e4b0576307c590810501d2397a780cc6b1d7618e478049a599e632246358ebb177e3d645474c5b9a6a05e44de8dc118b62692709cc6b1d7618e4709902d18a933fe6358bb51d752db65b68cff18e22ab47e68bc91ef13f3663f8c6b1d76313c7e68d329fa333fc6388fd0a05b31ac5538eba98d72c2478b8ab318d63cfc6a8902d1a0a306c5ac856b19e6322464f8a61150a0b5c6388fbf1386))) (q (q (ReplayFast.packedGroup 6 0x2bc664e856b14062c445788dcd1eca40ec66f8abd1b0d40ee6848dcc940737346f78c9d0ad6280c81d8cf3149e17a46448a171c0e362c6c482671341280e5018dcd04ce36245c38a0b14712f3603e8a8a940737346848a031b9a32742b58bcd155e2a746458a911a1230346c18d890c3a361c75a800b0d06263464c8d409407148c64a49c9992223ac4e44c97992e280a7c1cc97172e3e0a4d0c9a11a6931fe63f8c971c593cfe63f8cf11e7e071c6154c21992e30826c3cd8718fd3b7664b8edc9bd3325c6f48c7e9d373a6c63f4d939e2e364a67ecc9719f935664d08d58993b325c64e4f57992e3d5a67acf1719e9325664b8c949ea73d4c4d08d8498c7318c63f4c6598ca31fa56bcad715922a2a584cc97161232742b58cf3193d37365848c971bde32742b58aaf1b9a2df45848c971b9a37bc64e856b15fa305481d8cf30bd2322464f8c771916325c6068aaf146624e464a8e3f1ea6268464b8a1d1f8a34ec6c48cc519f938fe5488c431c7d2bf664b8bcd155e32742b58a9d15fa28a450f4b7d99e6322464f8bc916fa305481d8c771916325c6068a33127232545758f531342325c49c8c95146632742b58cf31912303450e8d3b1f8a33f47748ee70d252bae548863f1dee1a4c7738e3e96fb2c445be8a2b201d2df664b8bc916222bc46068b7d1eca325449c8cb715d6348480b4e3f99fa284469d4a1f992e32742b58c0d143e38fc7e88c9515762f345578ac11f362fb47b28efb16262bb47b04abb99fa33cc64482671b1223ac55d4e3f981a38fc5984f9b97562f345578a9d15822f6c5778a7f1f35287e64b8c0d143e3f4449c8c94943f325c6068b31143e24e464a4abb957627227cdc6931a163e6a7e8cbcd155e2b047e88c4317da3faa6e6cb09192e32742b58dcd207633cc6448c9f1b76325c2f48def193a15ac63b8c8b1b162a447a288271ca632527a2c5e91e8a164c8174dbba076305450889571b76290c6784dcd9612325c64e856b1b9a325c4d08f53155e37bc64e856b179a2a7457e89b3158a209c4568c951bbe3bec5f48ff5165a099c6c488eb199e2d4c3438dd71c822dbc7934ac59e2e325c4d08f5318fe26cc5158bab1bde32742b58aaf179a2b046668ac5155e2f345608bed1fd6271c77d4ac599fa2b146c98ba517ba362464a8abb190236145b88ecb1df62fa47864dcd962233cc64f8dcd1456403a6e6cc97162237346398cb7155e2f246988af115823d940118ae1192a3ec460f830f188d3d1664b8cfd1e8a310c64a4c779ea6268463b8a530a6e04ac73a8fc51a6937365148c971bde32742b58aaf17922a746458b7d1b9a325c64a8af11eca2abc5e48ccd16222b04005868319ae31a47618f291dea3bdc6ca8c3714ea165c7644c3799fa207c69f8c37196d365678b89a11ea6325c64a8ac115222e7c6ca8d9316b636143d587c31b7937367d890169b7b36f439b8dcc96fb2f245be8c9715e23d9464e856b155e2f2454e8c8b19e632245888bf30016335c80b8d2d1dee3ba476d863f196e2a4450e8c5b1eba33f25becfb1202d333e6c28d5d867a35746674ff5992e31fc64e856b18c92cb664b89a11ea637bc64e856b19162a4450787c31b823d3c6c24dc1937237026efca2b1ce53b2e765800a9e1b3c346324bdd97ba14fc6ef86911d97335c6858eca9367325c4d98c97165a209c4b981c9192a3d9458984a912ae3fd46304b2d955e2f345608bed1fd6271c77d49b399fa26cc413897303922cb464a49b3992e26847a98cfd1bde2cc47e88c9504ce2fa46c48abb13663612596cf651a7e2c4a7e8cc9718fe26847a98b31155e2f346668cfd1bde32742b58a9d0c7e3f4477b800719ae002c77d826717d22fc46c48fcf19e6318c5968c8916fa32cc26d8c071baa2d945a98fb31b09301e78b8c0701ea27ea598cc9713423d4c5578bcd199a33f45d58def193a15ac54e8fdb19162b045488b31155e2f346668bab153a2b047e8800720022eac005868319ae342c6968ecb1a822f6c29f8eef1acd40067f58efb06be3fc466b810f20022ef46ef861d1bb92cc664a8b31190a3612739cecb0015362664b8c9d0ad636247394c4397562f34557863f1dee310c53c9000938f0d7c62089c697db002c5f68cd71a163b2a4fdcddf17ba364a598cf1716b6324456b8d93174a2cc271fcaaf179a38fc5e68aaf1582335c4e38d0b06be3bec5f68eca9c7f002c7f58efb06be271c620cc411c7d2fb65778bec974b2f745d289fb1ace138a50fcaaf179a2a746628a1f104e335c68589d91d95287e0878ddc93b3287c4ec4cc5904e2eac5e68ac11a5a18744a0869319ae331466387bd1bee29bc538870914122bbc6118aef128206e45368a83089a39bc738818315ce2ba4696834b190e2c942508dd898471a4c696882708720aa48078c2316222e447f9896d1552302472c4f5d992e32742b58f7d1b1333cc6444a4f807640ea759cbdd13f535066ef8d4117b639c428a8eca9dcf325c78b8af1181a28a449c8f65192a2bbc7cb85d11b263b9c6788b7714861e3c72c4f7d992e3c5c64e856b19163acc7be49a1992e26827a9cf53192f325c78bc39516123c5c5278d890ad633cc7ae8f3f1f7a354464f4ebb8cce166c62a4a4f949e3aec7de8d63191a293c75d8bbf1f51358e7ae8d631e7d3ea67ae8f3f154e3ea2527ca4f1eba) (ReplayFast.packedGroup 6 0x3d3c6648a7504ce362465b83211aae38ec31785351b463b2265bcb8b0bce32dc68a837b1362306460f8b911d093d3e3e189e51e9d2f4e5e98de893c7278c65c8a8a96ff2dfc6315023a04630d45af8a8a987f33f42e8802315de2f2455a847f14ea18fc77b8693187e39947cb8f0f0d353f9e6f78c9d133e34cc7f38c95199a3d9454e8b1316a63d4c7d68eb51ce6357275acdef193a267c6998fe7192a33347b28a9d16263eb45a98f53199214a47b28bc9156a37a464e856b06f60dcc7398eb51df62fa46318bf11b622dfc52b4fad84aa3eb467d8f7896a732744cf8d331fce32545a98cfd193a267c6998fe7192a33347b28a9d16262bb455a8bc90ad637a46648a0f1b5e33d418885bd150e38846318bf11ec22dfc6068be91b8200c452bca570312379254ecc9517922a743498cd700163ec47384a9d999a3d946f48905142237bc64e856b156a2f2454e8c8b18263aec6f48ccd1eca32742b58ab517922a746458a91120a0c544fc4a9196a62a4275dcf531d762a446ae8d431412315a6aecc9d0ad63ad41338be918c635746c44d43993a15ac6798c8915822f2455a8bab1bd21a0c19f8e7314fe22745d98d431d3636245bf897f077e0cf47008b6516a22be45454ebb920a0c544fc4b539bd2099c5f48d891ca32d4c72849f99d7627e2666cab517922b046f48c9d0ad633346318b7f1f4e37a45bf8def193a15ac55a8bc9153a322c5f48bd917d237a459e8a9104ce36245a98dd697b33d4c5ec8a9104ce35746c44fa79f4e30341908ae1196e3ec477d8d1500622fc460f88a71bc93e9e5bf8cfd15de3de47cb8fa71b253de65e48ab50d261a0c7bc4ccd95822f2455a8eb515c233327f3cc9d133e34cc55a8bc9153a15ac6798c89177e33f47f38cfd17922ad40118b0f19ae31c40058fb11c792c3e77b8d2d0c7e3df27f3cf651dda318c7f38f65154e37a27f3cb1315da3f9c28582d71ec22c3a776ceb504923bb40054aa78c722a9c7358c54948b29147b94e3b810e38ea7bac7c31ee92f4e4828bd29ca32e2c6ebc3bf1bad37a66f48ca11ca137a66e68de89ca332746e6899f1a662c247288c150ad628347d18bc3193a267c6998bd1206e30545068c9d0ad633cc6448c17200e3c1c54588a51376382281bd03719912f0e6798c8918c62f0c81b8cc9182e401c7848f071516044c4dd8ea713e229745b55037982a3e8c5068aad193a15ac6798c631912092481b8d891a861a4c1a58d19190e2fa47838bf1164e399c5928b031ce139466e68c9d133e2c246998e5116de2c4464e8dcd133e34cc6618fcf181a209c4b981c9192a33bc68a8a1b148a1ba46e18a5f1a353f3e64e856b198633cc6448dcd133e34cc7e78d89153e335c3488eb31b262fa464e856b19e632246e6899f1a663f545458ac3200d2c465888d31181a31cc68389b89a6332742b58cf3191234c45888b09156e31f465b8bdb0d260d2c68c8c87141a3f3c6c48bcf17d2354c77f8c6317e204141248b27183e399c1388b2497b72c2454f8fcf1b112dbe7288c9d1b9a267c6998b0916de2c445ed89730392407c3498be91fda33ba5edcc9d0ad62f6c6318be91fb12dbe7288c9d1b9a267c6998b090ad62dbc64e899f1a6615ac5218cf31911290e5848a4312e6403a521cb0914862c746c48a9f0d263eec61e4a43961232742b58fd917b6318a5b7ccf319122dbc6398cb717d2290a5b7cc9d0ad633cc6448cfd156e37344cf8d3316de3f645218c63196e3efc62689da98fb286c63e4d1b838e346a661ccc312e6403a661cc9d1b9a267c6998cc3191234fc55c8693145a39ba661cc9d1b9a267c6998cc3163a362454f86931f7630f2661ccc3193a15ac7ec8c63181e3efc66b86911cda36247598d931faa2a2c4178c489987330c65b4ab9941a2ae269fcbd1156e3bdc807863f1a7d330e64e856b1b9a267c6998fd918c6330c7ee8fbf19ae1a441a58d1918e21a4c8058e6f178e39c27eecd891f9f35a47e78a8a99df2c4c6774fed9a2a283464e856b1fb23fb46318c1f04923a146a181c71fba36225b7cb1d1b122a7c3498fbb1879290e50689f1038e290c784900716de2a2c4f48e58963b35a458e4e51993a37344cf8d33161215ac6648e51162233cc644900318e632dc60b8cf0a00732742b58e5119e62c446e68b09200637bc64e856b19e632246988b111b9a267c6998cc9143233f45568c7f1f7e1a4c6388fbb05ae32b46788cb715da386c13890331dfd33c650c89f1038e33c480389bb151533c66788f3f14863c24783811316d53fb608287cb1e0d39467288b08999337bc64e856b1522322c6648fec9ca328a46f78c9d1b9a267c699856b19e632244d08c7f17b630344138973039232547b28b1312ae394418a8c60937b37bc64e856b137a36d453550039bde32744cf8d331912268463f9003192a3efc3498c711f760b5c6568fc919ea2b4c4de8a4502f23b02569ccb70b7a017470e4d3f992a34fc65b8ad31a3e3efc77850039342091c64289bd20063d4c7188a8a95732ae463e8cb697b30c547a74bdb9f7e1a4c1a58cd71a321a445ed8e6f178e39c25edcbdb17b239c263fcc9d133e34cc2b589a118c631fc5bc8a8a937332dc64a8a450dd2286c6e181c713e136be4dc8dae9b9b37347ab89d31f06294a6e6cdcd1406293c6844a0394062c445788a2b201d)) (q (ReplayFast.packedGroup 5 0x286460b8b7918c609247f88c950f863fda713cc9d1c4e2a2a610ca81184235642b58fdb1c452d0e5148b430c2e28a45a180bd1506278454089a3133e32742b58fdb1c462b446c18f2c968728a476e8b42933f32744cf8b091a662a045418bd514522f2455a8d8f0d263afc7158cd31f5e32742b58fdb1c4628b47a18a7719fa2eac7ca8ef5192a33cc71c8c8915be32147198a7313412eae5408a2917aa2f245d582491e462a4c54a8e351c662b9471c4f439452363c349890b0b2e3e547a180bd0c2e2e7a53bca2917aa29dc55a8aab1c7127864f08a2895032a045144bd597aa28a2541ca83145328a46a88de8945328345144c0b98162a2c60b89bb19f128366f48437141a37a45c28be91e1128a65148c9d133e2c246998fe718263d945088c91162640346544fe7993a267c6998fe715de3d946f78aef1eca3f9c64e899f1a662f4c5778f651fce305467e8c9d133e34cc6648a7515822f2455a8bab1bd232742b58aa71ee6318c6328a090492396c7ca4cc99fce374c6644bd3962640346544def992a37bc60a8bd319922d2c1338d889bdf2c4c8068ca8982732742b58cf3191228445e48ab518261a4c6f78a41192a27241338d889bdf37bc64e856b19e632246648bc1193a15ac6798c89142226f46648023182a2ad44ea8a451bd127564ea889b1f9634b45458693122e355c8124bc1990a3252520c0231481304e60a8de91826355c5228bc0992330545228de8942337bc64e856b19e632245088c95190a33241338d891bd20dec6f78c91077e3b547a94c85990a283c56b8f5294232f2455a8de918262844737863f19ae18fc55a8bc900463bdc3498bc11db639c266bcf651626142c2068ef719ae31c400582d71df61d2c70e4e6f942233247378023141e37bc64e856b19e632247768f7918c63ba48118b3b1ea539be7b28b130a163de47d68e6e96772cec65c8a58942332742b58cf3191228447b28de91dda2a9c6314a118046284455a8bc91ef23ba462d863f1dee335c0058fb11ce13ba60118bc9156a3ba466b800b1f6239c25a5cde917d22d2a6e9cc151ba637a2577cfe7182a37bc64e856b19e6322467e899f1a662b0455a8de915de3d3c7f38def193a15ac6798c89177e33f44cf8d33187e33245078a6f17ce408c7be89e31ea529be0118cfd15de305464e856b19e632245608bc9156a2eac6f48d891dd214dc349834b18e229bc53f8f971a3238f47338b771766364c4108b01160e29ec60c8bef16fd3d3e64a8f4f182a37a44828bd31992099c6c48b8b077e37fc5b88be91a6d3d3e7a78de91a7a30547ba8de89a7b33241338d891a7a2f347284f4f9ea6) (ReplayFast.packedGroup 2 0x2e045848a391612284c5a14b8196122e045a14b0996122d0c5148d891ad227847134a2985b228a2584cb09150627845a18c9d0ad62a044d18c97184233cc5688c891706302a540ca83150227845a18a29193a15ac5e78aad1b1e1a4c4d18c9719e6388c6448f2d1516))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000040100000000040080060000004000040482000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000040100000000040080060000004000040482000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
    exact eq.mpr (j4.mpr trivial)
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
  have b48 : plus l z d 48 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ _s 47 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
  have b51 : plus l z d 51 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
  have b53 : plus l z d 53 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 53 = true ↔ _s 52 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b112 : plus l z d 112 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ _s 47 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b126 : plus l z d 126 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 126 = true ↔ _s 61 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 61 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
  exact peel_all [8,34,47,58,66,97,103,106,114,134,161,162,175,186,224,234,252] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b48,b51,b53,b57,b67,b80,b81,b87,b93,b112,b117,b126]) rfl
