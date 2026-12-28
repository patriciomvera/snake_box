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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4555237)) (leaf 66526426865737)) (.fork (leaf 4571573) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 4538837) (leaf 1030033818471898054197563752480)) (leaf 4227357)) (.fork (leaf 583) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 69823216607263)) (leaf 653)) (.fork (leaf 56187573) (leaf 57252663))) (.fork (.fork (leaf 17044108140551) (leaf 117110136316053)) (.fork (leaf 24740152582149) (leaf 47830836387863))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 85221748859011)) (leaf 4260161)) (.fork (leaf 4473267) (leaf 4456873))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 119311441764553)) (.fork (leaf 136905372803273) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 62129454243913)) (leaf 53332287332425)) (.fork (leaf 29138736029701) (leaf 4505987))) (.fork (.fork (leaf 4440533) (leaf 4424141)) (.fork (leaf 4506061) (leaf 35738356146207))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 673482905652448238364382052364)) (leaf 693292364427837485998026178568)) (.fork (leaf 44535388905489) (leaf 442032743119))) (.fork (.fork (leaf 4292893) (leaf 4211047)) (.fork (leaf 4555177) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 99509896421429)) (leaf 55056939)) (.fork (leaf 25840603750407) (leaf 4260121))) (.fork (.fork (leaf 4506083) (leaf 460288582399)) (.fork (leaf 124801482793059) (leaf 50064736314))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 65427854876743)) (leaf 673482905652376172523805573128)) (.fork (leaf 44) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 54352341) (leaf 440690401997)) (.fork (leaf 1228113899115955198964373258352) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 4260113)) (leaf 118211393167559)) (.fork (leaf 931005867408065628105368862776) (leaf 452637237995))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 70927023825007)) (.fork (leaf 58384717) (leaf 97318390276241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 822053844696854088489839919116)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4210971) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 55531042086981)) (leaf 792339655980340863884071403552)) (.fork (leaf 48856629288) (leaf 4571553)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 643)) (leaf 4596271)) (.fork (leaf 58022805) (leaf 56335047))) (.fork (.fork (leaf 122) (leaf 4227441)) (.fork (leaf 4309361) (leaf 58384753))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 55040553)) (leaf 47833655336967)) (.fork (leaf 464852542219) (leaf 51129237069837))) (.fork (.fork (leaf 141304224686273) (leaf 62128917192781)) (.fork (leaf 473846227747) (leaf 648721082183211673325238550535)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 4571567)) (leaf 671)) (.fork (leaf 121509793800269) (leaf 58384719))) (.fork (.fork (leaf 53565813) (leaf 46732801155093)) (.fork (leaf 132507192058031) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 96211495673871)) (leaf 1138976170883411369896697167948)) (.fork (leaf 647) (leaf 4243813))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 35736342700049)) (.fork (leaf 593) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4374849)) (leaf 61029942616163)) (.fork (leaf 132503030833297) (leaf 66528440148023))) (.fork (.fork (leaf 136905372803241) (leaf 4235779)) (.fork (leaf 4325759) (leaf 4243717))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 53332287234073)) (leaf 96214716899343)) (.fork (leaf 53332689936415) (leaf 4440469))) (.fork (.fork (leaf 4407775) (leaf 132507191861423)) (.fork (leaf 4309265) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 136904835899561)) (leaf 53582199)) (.fork (leaf 132506789388457) (leaf 131404458745903))) (.fork (.fork (leaf 54663675) (leaf 66528306044981)) (.fork (leaf 134702322458677) (leaf 14844950634499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 767577834835439091427274276902)) (leaf 56171187)) (.fork (leaf 121510062301325) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 42817151055) (leaf 138003542139035)) (leaf 87421577486363)) (.fork (leaf 88521223397517) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4268551)) (leaf 134705544077493)) (.fork (leaf 443643552467) (leaf 4587991))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 5021748)) (.fork (leaf 139103053652125) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4563499)) (leaf 58384685)) (.fork (leaf 34636696870935) (leaf 64328208916533))) (.fork (.fork (leaf 122606218076303) (leaf 673482905652448238364382052360)) (.fork (leaf 665) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 437468783299)) (leaf 132506789159081)) (.fork (leaf 52212482138) (leaf 47782756376))) (.fork (.fork (leaf 55614063) (leaf 136903761928345)) (.fork (leaf 57645927) (leaf 4489633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 53331750395921)) (leaf 639)) (.fork (leaf 4391295) (leaf 39192829977))) (.fork (.fork (leaf 54696447) (leaf 55433817)) (.fork (leaf 4555201) (leaf 53614971)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 120406926254107)) (leaf 250)) (.fork (leaf 439213826761) (leaf 1183547452611514839356069363806))) (.fork (.fork (leaf 138003407790235) (leaf 62128917192783)) (.fork (leaf 53331750395977) (leaf 52642485))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 53025075)) (leaf 931005867666333555936184696888)) (.fork (leaf 117111747322053) (leaf 4243757))) (.fork (.fork (leaf 70927023808577) (leaf 4522419)) (.fork (leaf 69826572574767) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 7129)) (leaf 25839664226311)) (.fork (leaf 53332287348809) (leaf 53328528793617))) (.fork (.fork (leaf 56548065) (leaf 42414448713)) (.fork (leaf 44535388905541) (leaf 4243741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4292973)) (leaf 4555181)) (.fork (leaf 106115691372719) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 4555257)) (leaf 58384669)) (.fork (leaf 4497955) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4440525)) (leaf 56892171)) (.fork (leaf 693292364427837485998026178580) (leaf 62127843418185))) (.fork (.fork (leaf 95111044505613) (leaf 26941189365777)) (.fork (leaf 35737416605737) (leaf 4358523))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 97318389293101)) (leaf 436126442177)) (.fork (leaf 4243795) (leaf 139104127590573))) (.fork (.fork (leaf 16079800114231795843) (leaf 15976151900248694787)) (.fork (leaf 52883652708) (leaf 53331750363153)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 62129856897071)) (leaf 473980461859)) (.fork (leaf 141303956250817) (leaf 124808731320451))) (.fork (.fork (leaf 132503030849709) (leaf 132505178579089)) (.fork (leaf 114909770817677) (leaf 970595771292620742025836265480))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 136904835915945)) (leaf 4325661)) (.fork (leaf 4587981) (leaf 451160662759))) (.fork (.fork (leaf 55450203) (leaf 39033669476355)) (.fork (leaf 105015105871919) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 58384705)) (leaf 599)) (.fork (leaf 4374813) (leaf 4440499))) (.fork (.fork (leaf 35738356211743) (leaf 43085619283)) (.fork (leaf 645) (leaf 70926621089889))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 812149115899509319876720754696)) (leaf 136905372803301)) (.fork (leaf 57105189) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 139104664330421) (leaf 172)) (.fork (leaf 114912858284177) (leaf 708149458509379421723259224078)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 33538661785629)) (leaf 470758843163)) (.fork (leaf 112711552868493) (leaf 136905775325399))) (.fork (.fork (leaf 51407077454) (leaf 62129856897103)) (.fork (leaf 911196408632676376074215096368) (leaf 4325753))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(endC h 31 true (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 42334217674757)) (leaf 57730333810761)) (.fork (leaf 53205321) (leaf 54483429))) (.fork (.fork (.fork (leaf 455724622579) (leaf 103916265447477)) (leaf 69826438291503)) (.fork (leaf 4210975) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 53331750412305)) (leaf 53942691)) (.fork (leaf 45636067449) (leaf 141304224751857))) (.fork (.fork (leaf 48453926946) (leaf 14844413698051)) (.fork (leaf 615) (leaf 55531042054213))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 139104664461493)) (leaf 114912724066449)) (.fork (leaf 1168683104938148213610415063128) (leaf 70925010083873))) (.fork (.fork (leaf 53330676293657) (leaf 114912455598217)) (.fork (leaf 101716973658265) (leaf 100617327796375)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4358455)) (leaf 70926889394241)) (.fork (leaf 4358441) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 4587973) (leaf 68725987057741)) (.fork (leaf 827006209981051255601953816590) (leaf 443375084243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 445120127705)) (leaf 1084509830362490931464203714614)) (.fork (leaf 58203051) (leaf 57826173))) (.fork (.fork (leaf 4227393) (leaf 4506085)) (.fork (leaf 4587985) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 18144022454287)) (leaf 4456953)) (.fork (leaf 31339638497305) (leaf 55810695))) (.fork (.fork (leaf 134702591025205) (leaf 681)) (.fork (leaf 54303183) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 4440501)) (leaf 445254361817)) (.fork (leaf 4522451) (leaf 58384657))) (.fork (.fork (leaf 62127843418129) (leaf 136905641074869)) (.fork (leaf 80823433846787) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 4555263) (leaf 732911281978543932467369508872)) (leaf 118209782210711)) (.fork (leaf 4473335) (leaf 69825498701903))) (.fork (.fork (leaf 130307497500845) (leaf 4440517)) (.fork (leaf 124808194449539) (leaf 119311307448473))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 62126769446957)) (leaf 4538785)) (.fork (leaf 461496689413) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 140204577906811)) (leaf 732911280207620468745741565960)) (.fork (leaf 55073325) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4456841)) (leaf 4489675)) (.fork (leaf 4489725) (leaf 54319569))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 467805692693)) (.fork (leaf 122606352326811) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 58384737)) (leaf 629)) (.fork (leaf 48051224604) (leaf 62129856700463))) (.fork (.fork (leaf 119311441764505) (leaf 70927023808625)) (.fork (leaf 4424149) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 119311441666201)) (leaf 53331750412365)) (.fork (leaf 1228113899115946189564484649072) (leaf 4243797))) (.fork (.fork (leaf 4424177) (leaf 4358465)) (.fork (leaf 464718308107) (leaf 55630449))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(endC h 47 true (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4342041)) (leaf 53332555767885)) (.fork (leaf 53795217) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 56630687899719) (leaf 4391281)) (.fork (leaf 4342047) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 54843921)) (leaf 4555235)) (.fork (leaf 99509359501333) (leaf 139104933028021))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 57731139051561)) (.fork (leaf 4407703) (leaf 66526963769429))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4473303)) (leaf 85214231765019)) (.fork (leaf 53330676293663) (leaf 24740957921293))) (.fork (.fork (leaf 53926305) (leaf 48185458718)) (.fork (leaf 792339658304644129070137081888) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 106115288703129)) (leaf 4456945)) (.fork (leaf 136901614297269) (leaf 141304358969585))) (.fork (.fork (leaf 4276601) (leaf 1228113899115955196763739390064)) (.fork (leaf 52822711) (leaf 46574649350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 53221707)) (leaf 69823350956063)) (.fork (leaf 822053845287203943693542834188) (leaf 4522487))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 47832447000599)) (leaf 125909315919971)) (.fork (leaf 30238247673863) (leaf 70926621139033)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 693292363247137775041065943048)) (leaf 103915996995637)) (.fork (leaf 44535523123217) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 18143888220177)) (.fork (leaf 35736342732817) (leaf 4473337))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 56875785)) (leaf 1158785629363639204299945443412)) (.fork (leaf 140203907735727) (leaf 470624609051))) (.fork (.fork (leaf 39034206347267) (leaf 54335955)) (.fork (leaf 4440461) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 1228113899115955198962762645616)) (leaf 136901614280857)) (.fork (leaf 631) (leaf 54893079))) (.fork (.fork (leaf 42682916941) (leaf 4473289)) (.fork (leaf 99509627953173) (leaf 4489645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56630687883271) (leaf 58219437)) (leaf 114912455172233)) (.fork (leaf 132506789404841) (leaf 121506840682651))) (.fork (.fork (leaf 132505178579145) (leaf 41877512257)) (.fork (leaf 55530505150469) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 29139004465157)) (leaf 95115071070253)) (.fork (leaf 4588017) (leaf 29140078338053))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4243715)) (.fork (leaf 58186665) (leaf 911196409186092210183895384112))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4260209)) (leaf 58383297)) (.fork (leaf 134706081079523) (leaf 51272843340))) (.fork (.fork (leaf 70925010280529) (leaf 4538755)) (.fork (leaf 86322065793051) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 1262776220732490710621275799678)) (leaf 31339772813337)) (.fork (leaf 85214097530891) (leaf 467671458581))) (.fork (.fork (leaf 7194383321030331514884) (leaf 110512261177481)) (.fork (leaf 98416693764227) (leaf 4211019))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [43, 51, 3] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 53332287299657)) (leaf 4587989)) (.fork (leaf 444985893593) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 58384767)) (leaf 4268551)) (.fork (leaf 58384761) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 57629541)) (leaf 1109271653573455062324326301760)) (.fork (leaf 53823291506) (leaf 125906229502117))) (.fork (.fork (leaf 4571585) (leaf 698225385127853240133640929290)) (.fork (leaf 812149115899509316028228730888) (leaf 124807791796355))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 48934106112023)) (leaf 822024830477183337389646970892)) (.fork (leaf 1049843277800734667185862017064) (leaf 4342033))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 43488321625)) (.fork (leaf 35737953558581) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 87421711769627)) (leaf 4473301)) (.fork (leaf 69826572574823) (leaf 128108474425541))) (.fork (.fork (leaf 107211712913411) (leaf 141304224768245)) (.fork (leaf 132505178546321) (leaf 1138976170440675999679115264076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 44535522664463)) (leaf 45631544647683)) (.fork (leaf 106113677861009) (leaf 139105066262651))) (.fork (.fork (leaf 105015642841239) (leaf 141304224751809)) (.fork (leaf 70926889525345) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 1158785629363652716749034913876)) (leaf 911196409186092209084383756336)) (.fork (leaf 120406926319643) (leaf 38521659407))) (.fork (.fork (leaf 4424097) (leaf 4424073)) (.fork (leaf 53778831) (leaf 56154801))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4366867)) (leaf 101717107974313)) (.fork (leaf 35737416622125) (leaf 53328528777233))) (.fork (.fork (leaf 4440523) (leaf 18144022437911)) (.fork (leaf 72019286728707) (leaf 140203773255855)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 53975463)) (leaf 67626341195803)) (.fork (leaf 4211023) (leaf 85218258280459))) (.fork (.fork (leaf 4473237) (leaf 56498907)) (.fork (leaf 4309253) (leaf 4358445))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(monoC true 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 454113813233)) (leaf 70926620958785)) (.fork (leaf 623) (leaf 133))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 473711993635)) (leaf 1129071441495734758279361364040)) (.fork (leaf 101716972740661) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 443777786579)) (leaf 111610833232003)) (.fork (leaf 4325729) (leaf 12645390409731))) (.fork (.fork (leaf 59930162520133) (leaf 452771472107)) (.fork (leaf 4522421) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 30239724216359)) (leaf 4276521)) (.fork (leaf 575) (leaf 437737251523))) (.fork (.fork (leaf 435992208065) (leaf 4243739)) (.fork (leaf 458812007165) (leaf 56629748359175)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 633)) (leaf 4210991)) (.fork (leaf 4325697) (leaf 17044242358287))) (.fork (.fork (leaf 69827243728991) (leaf 106113677893785)) (.fork (leaf 66528440279095) (leaf 4538765))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 2163392811492445440261135065858036871672676356)) (leaf 43432789811215)) (.fork (leaf 100617059377319) (leaf 1030033819615609698666218192928))) (.fork (.fork (leaf 4243787) (leaf 56630151028807)) (.fork (leaf 140204713140347) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4465183)) (leaf 1148876064014398190837610709072)) (.fork (leaf 641) (leaf 54628696190))) (.fork (.fork (leaf 4538769) (leaf 4342113)) (.fork (leaf 5014110) (leaf 4588003))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4243781)) (leaf 140200686117039)) (.fork (leaf 95115071037453) (leaf 4260217))) (.fork (.fork (leaf 4587983) (leaf 69826975162423)) (.fork (leaf 106114751783085) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 54499815)) (leaf 57731273269289)) (.fork (leaf 62127843385361) (leaf 134702322327605))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 48932092846103)) (.fork (leaf 98) (leaf 67626072694811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 21442020302851)) (leaf 53331750412361)) (.fork (leaf 812149115309177476872504115208) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 4506097) (leaf 4456849)) (leaf 54680061)) (.fork (leaf 46734143692805) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 66524279119897)) (leaf 52231030431771)) (.fork (leaf 4235779) (leaf 5014111))) (.fork (.fork (leaf 4571561) (leaf 88521357615255)) (.fork (leaf 822053845287203943693542785036) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 1247920940039705221737177874552)) (leaf 454248047345)) (.fork (leaf 99515801968661) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 62125695672337) (leaf 96218744414255)) (.fork (leaf 1059748007188411278803332268172) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 99517815234611)) (leaf 4505997)) (.fork (leaf 68727597867061) (leaf 226))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 47245819920)) (.fork (leaf 1015176725534081272640691126410) (leaf 53286355050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 70927023808609)) (leaf 4530727)) (.fork (leaf 4571529) (leaf 55530236715013))) (.fork (.fork (leaf 51809779796) (leaf 121510062301261)) (.fork (leaf 138003407855771) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 125909316690019)) (leaf 802244386511814691661852196868)) (.fork (leaf 53332555767837) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 136901614280873) (leaf 693292364427729395758477246472)) (.fork (leaf 4227353) (leaf 131403384938543))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912724033677) (leaf 62125695688749)) (leaf 70927023743073)) (.fork (leaf 53008689) (leaf 55417431))) (.fork (.fork (leaf 94018647187587) (leaf 4489627)) (.fork (leaf 80814775779332) (leaf 1030033819615609698665949691936)))) (.fork (.fork (.fork (.fork (leaf 4571533) (leaf 458677773053)) (leaf 1138976170883411369896696709196)) (.fork (leaf 458543538941) (leaf 48933972287513))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4243789)) (.fork (leaf 40669405231) (leaf 127008827564131))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 1178586625400023222798062420060)) (leaf 45501833335)) (.fork (leaf 4358513) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 56924943)) (leaf 463241732871)) (.fork (leaf 56908557) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4555261)) (leaf 1030033819615609697566438064160)) (.fork (leaf 1143928535577249675705230868558) (leaf 119311039013061))) (.fork (.fork (leaf 450892194535) (leaf 139103053717709)) (.fork (leaf 434515632827) (leaf 51133264076869))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4522395)) (leaf 130304007577645)) (.fork (leaf 1134023806189555049689116655690) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 57285435) (leaf 5218911)) (.fork (leaf 35738356211759) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 66528305913909)) (leaf 56138415)) (.fork (leaf 95117218521101) (leaf 133606166782051))) (.fork (.fork (leaf 17043571204103) (leaf 4440451)) (.fork (leaf 4407731) (leaf 76424849481731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 127005338443943)) (leaf 35737953542169)) (.fork (leaf 4276505) (leaf 134702322065461))) (.fork (.fork (leaf 4260137) (leaf 24740957888517)) (.fork (leaf 4358501) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 464584073995)) (leaf 841863303177095435342177665044)) (.fork (leaf 69827109511271) (leaf 440556167885))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 475322802985)) (.fork (leaf 99517413531813) (leaf 35736342749209))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 35736342732825)) (leaf 62128917192777)) (.fork (leaf 50601672770) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 106115288719541) (leaf 38655893521)) (.fork (leaf 132507057627309) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 53332287348761)) (leaf 1084509830362490931463398277174)) (.fork (leaf 70927023611969) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 4374801) (leaf 4325687)) (.fork (leaf 134705812644067) (leaf 61029808201775))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 16084304263614980227)) (leaf 4440573)) (.fork (leaf 70927023349823) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4473257)) (leaf 72018749874179)) (.fork (leaf 4424105) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 138005287166179)) (leaf 30238650343447)) (.fork (leaf 66527500738601) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4456919)) (.fork (leaf 4538839) (leaf 688339999733990172990103502854))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 68727732084829)) (leaf 53330676293649)) (.fork (leaf 1247920940039705221736103870584) (leaf 463107498759))) (.fork (.fork (leaf 56367819) (leaf 55827081)) (.fork (leaf 635) (leaf 4456951)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 132507057823917)) (leaf 4440493)) (.fork (leaf 18143888236565) (leaf 50467438656))) (.fork (.fork (leaf 67626206978075) (leaf 58384695)) (.fork (leaf 54876693) (leaf 438945358537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(monoC true 17 8 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(monoC true 12 5 (by decide)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 457335431929)) (leaf 120407194820635)) (.fork (leaf 136905641205941) (leaf 95110776053773))) (.fork (.fork (leaf 42334217805837) (leaf 1064700371882249584611865968782)) (.fork (leaf 4432411) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 141304224768237)) (leaf 18144022437905)) (.fork (leaf 4456905) (leaf 51132995575837))) (.fork (.fork (leaf 4489613) (leaf 66524279119913)) (.fork (leaf 4505993) (leaf 136904835670185))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 106115557138605)) (leaf 55958169)) (.fork (leaf 66526426865689) (leaf 53188935))) (.fork (.fork (leaf 4571523) (leaf 742796666782183246296282071052)) (.fork (leaf 4227449) (leaf 51132727140421)))) (.fork (.fork (.fork (.fork (leaf 4522401) (leaf 980510172086854270676569718796)) (leaf 106114751766697)) (.fork (leaf 53959077) (leaf 70926084087873))) (.fork (.fork (leaf 4473317) (leaf 4276553)) (.fork (leaf 57088803) (leaf 72019286745091))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 625)) (leaf 119307280490633)) (.fork (leaf 53330676293661) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 585)) (leaf 139104127393965)) (.fork (leaf 4538827) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 58039191)) (leaf 56628003282983)) (.fork (leaf 69823216672815) (leaf 26941055115281))) (.fork (.fork (leaf 55530505183301) (leaf 69825498701855)) (.fork (leaf 767577834835439090877182820374) (leaf 133605898084451))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 577)) (leaf 4391289)) (.fork (leaf 4530727) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 56351433)) (.fork (leaf 871577492225609516479488393248) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 110512261243017)) (leaf 85218258313243)) (.fork (leaf 130303739076653) (leaf 4407707))) (.fork (.fork (leaf 66527500754985) (leaf 99513654485043)) (.fork (leaf 138005018599603) (leaf 140204444672215))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4538831)) (leaf 53332690018385)) (.fork (leaf 141304358985951) (leaf 134702322573365))) (.fork (.fork (leaf 4563499) (leaf 4522389)) (.fork (leaf 4243835) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 4506057)) (leaf 1049843277800734667185996464168)) (.fork (leaf 128106594902153) (leaf 43354087511))) (.fork (.fork (leaf 40132468775) (leaf 96217938927759)) (.fork (leaf 4407759) (leaf 40266702889))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 5021876)) (leaf 114912858317001)) (.fork (leaf 70926889607261) (leaf 95119232573485))) (.fork (.fork (leaf 96214717030447) (leaf 472369652513)) (.fork (leaf 1129071441495703231432567619656) (leaf 132506789388489)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 931005867666333557036501762104)) (leaf 455590388467)) (.fork (leaf 58399683) (leaf 432904823479))) (.fork (.fork (leaf 120407060602907) (leaf 66528037642343)) (.fork (leaf 57731273482279) (leaf 107212249784323))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4292891)) (leaf 58006419)) (.fork (leaf 673482905652448238364382035976) (leaf 55990941))) (.fork (.fork (.fork (leaf 470893077275) (leaf 841863304062557166928214392852)) (leaf 4301323)) (.fork (leaf 935920755438411884356153589818) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 53762445)) (leaf 4571547)) (.fork (leaf 4211071) (leaf 4456911))) (.fork (.fork (leaf 139105067229307) (leaf 66526963769417)) (.fork (leaf 66526426767385) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 72018481422339)) (leaf 4210999)) (.fork (leaf 137997233119323) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 119310502109321) (leaf 4325657)) (.fork (leaf 66527500755017) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 1129071441495734758279226654792)) (leaf 4456865)) (.fork (leaf 4210951) (leaf 688339999733882083300511727622))) (.fork (.fork (leaf 88521357598865) (leaf 133606032564323)) (.fork (leaf 46732801122309) (leaf 66524279136309))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 15971647750865510403)) (leaf 955748349207967563039883952259)) (.fork (leaf 55528894341157) (leaf 4424081))) (.fork (.fork (leaf 4588005) (leaf 57269049)) (.fork (leaf 121506572230797) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 836910939368709853920291733522)) (leaf 4571537)) (.fork (leaf 4432411) (leaf 472235418401))) (.fork (.fork (leaf 44964896879) (leaf 55777923)) (.fork (leaf 457066963705) (leaf 1163730740281207899548793618518))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 86322064891931)) (leaf 48933703852103)) (.fork (leaf 911196409186092210184164016208) (leaf 41743278143))) (.fork (.fork (leaf 25841275035655) (leaf 1247920940039705221737177612408)) (.fork (leaf 54532587) (leaf 4473305)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 871577492225609516479219892256)) (leaf 106113677910169)) (.fork (leaf 655) (leaf 26941189365801))) (.fork (.fork (leaf 58384665) (leaf 136903762043081)) (.fork (leaf 35736342749201) (leaf 4227369))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 53328528744465)) (leaf 443509318355)) (.fork (leaf 62125695672361) (leaf 478410187567))) (.fork (.fork (.fork (leaf 53598585) (leaf 4489665)) (leaf 46440415236)) (.fork (leaf 4424129) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 66528037642313)) (leaf 99513654485013)) (.fork (leaf 136905775308983) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 58384741) (leaf 121510062301381)) (.fork (leaf 114912724033613) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 46734412161093)) (leaf 51944013910)) (.fork (leaf 4440475) (leaf 97318524526737))) (.fork (.fork (leaf 4407727) (leaf 4506063)) (.fork (leaf 56628003266567) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 4309255)) (leaf 871577492225609516479488393296)) (.fork (leaf 437334549187) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 31339772813353) (leaf 56711925)) (.fork (leaf 4497955) (leaf 1257824460501553204927940493436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 53332287348821)) (leaf 439079592649)) (.fork (leaf 457201197817) (leaf 4456897))) (.fork (.fork (leaf 58384681) (leaf 435857973953)) (.fork (leaf 101716973494325) (leaf 132504104607917)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 47380054034)) (leaf 4596271)) (.fork (leaf 88521223381137) (leaf 4538829))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 4522493)) (.fork (leaf 141304358985975) (leaf 57072417))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 88521357615247)) (leaf 105015105904687)) (.fork (leaf 1079557465668652625655670014100) (leaf 4440549))) (.fork (.fork (leaf 43756789853) (leaf 52228882915351)) (.fork (leaf 56531679) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 85218258296859)) (leaf 970605442699177659059233914888)) (.fork (leaf 16079734143533146123) (leaf 4342021))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 53401953)) (.fork (leaf 55253571) (leaf 87421577420827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 461630923525)) (leaf 69827243532351)) (.fork (leaf 4489679) (leaf 112711552966797))) (.fork (.fork (leaf 136903762026649) (leaf 1119161876109595754168954421316)) (.fork (leaf 130) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 53332555702301)) (leaf 42336097181701)) (.fork (leaf 1005271995260933923337441165334) (leaf 96210421866511))) (.fork (.fork (leaf 49796268086) (leaf 62129722466349)) (.fork (leaf 139100905971885) (leaf 65427989127267))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 125908377215173)) (leaf 461765157637)) (.fork (leaf 58384725) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 106115691307167) (leaf 85221614641283)) (.fork (leaf 437603017411) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 56515293)) (leaf 69827243728959)) (.fork (leaf 132505178595533) (leaf 116008879808643))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 1158778375661147563935220793428)) (.fork (leaf 1247920940039705215139034103928) (leaf 4489713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 649)) (leaf 46843117578)) (.fork (leaf 57662313) (leaf 4522489))) (.fork (.fork (leaf 42145980485) (leaf 35737416605713)) (.fork (leaf 85214231748619) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 70927023824991)) (leaf 96218475782191)) (.fork (leaf 464449839883) (leaf 99513654517813))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 53746059)) (.fork (leaf 29140078370853) (leaf 45099130993))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 46173003905)) (leaf 53332287299617)) (.fork (leaf 4407767) (leaf 4334095))) (.fork (.fork (leaf 4538779) (leaf 125907840344261)) (.fork (leaf 4210967) (leaf 88521223397525)))) (.fork (.fork (.fork (.fork (leaf 96211495673899) (leaf 30239724199943)) (leaf 136903762026697)) (.fork (leaf 1030033819615609698666218127392) (leaf 62129722662957))) (.fork (.fork (leaf 42334217707533) (leaf 4227345)) (.fork (leaf 105015105675311) (leaf 121510330671253))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b8c5414b0d95020fc45414b0b950206945414b0995020cbc5414b07950224145414b059502189c5414b03950212345414b0195021a742bc4aff95020eac2bc4afd8c0601a257dc58115012be630188fa95ef180c3ec4af58c0613ba579c603086e0c7a578c64915052bbe4658a8295db17c45414aeb85a62a0a4cac99515052ba6541861d04c12b9e4498a8295cb16ec5414ae3854a2a0a570c72715052b7e2158a8295bb042c5414adb8fae2a0a56cc4ed15052b5e0e78a8295ab0d745414ad3950218ac5414ad195020c0c5414acf9506123c5404acd95061afc5404acb95020f345414ac9950602cc5404ac7950622845404ac59506171c5404ac395060ad45404ac19506234c5404abf950608dc1304abd95061ab4130497192e22a0a55dca8304a62a0255cc3d715052ade05d8a82956b22b45414ab38ba22a0a558c2c115052abe39a8a82955b180c0d54aab8b6e11ec2658691042a1ef409987690fca0edc0314aa98e3e09aa53dca7b09b20a72550c6fb150626544c88a84954f1f4c2e784991546292427c83c9154e29ec5248a45153e0b241ea829d0616136411f811702962a82553c29106a20a72550c59515412a8e522853715452a9611886a7146628dc3db4aa38dda2a864cf8358953f23a44dc82250c1e29f254ec897150f13c4464492194ee1ea44ad895900920dcc3fa843f115e1b9c1af880d071524964348925123e24843fa843f00de0fd2492ca770f52036c373806f0fea249421f4a9b952e2a4454d8485112e13c43b880a314fe2324102806f150e10fc4a589f104a92a1e2df8485112e13c40518771150d2a6e5488a970ee21214051894f12aa2a6612a89ed0ae92a5e2df8a9183a22a563a6820510d22a4c54a8921124a2a4254aca9504e619ec3a682cf040a22bc03789d1087d2a5606d83f50f5229dc48f87f49527248c4938a9194ee1fd4547c6e70f512a361de89f913e623f40108561151715d44a5825495130e2c21f4a878aea29fc4fb88c9087e08140374a85840e012a540c86715012a0e2c48a818d260e8a53fca7f1296254c12a89ef115d29fe2ba89ed13ea09544a688ae94fb299c3514a7b910e29e641688e905cd29de301850e94eb089c2544a73875e12a2538c029095129be45d84a894db17742544a6b89521e5c0c84a698952065c0c84a6789520c8c0c84a6589520f1c3694a63895202ac3694a618952226c3694a5f8a0e15e252ec1e50af1296e32c857894b30dac2bc4a57808215e252ac8db0af1294e13686d294a31b743694a4f87d61b4a526c0d10da5292e31a86d294931b4c3c383e2948f1b4c36583e2948b1b4c45983e294871b4c2eb83e294831b4c39c83e2947f12a40d480c6947b12a419980c6947712a400980c6947312a448480c6946f1b4c36c831e946b1b4c1f2831e94671b4c065831e94631b4c3ce831e945f21ec2bc4a2d856215e2515c72f0af128a608c8578944f1f842bc4a2589f615e2511c1d90af128863278578943f0d8c2bc4a1d807615e250dc3530af128662bc802704c1285e2bc82c704c128562bc844b04c1284e2bc866704c128460a480c6941f0e540634a0d80ee031a505c86f018d28262c980c6940f0cdc0634a058c5a031a501c309018d28063bf80c693ff0f4c06349fd818e22a43c949fb818e0af43c949f9818e10ec3c949f7818e1fbc3c949f5818e14243c949f3818e079c3c949f1818e0db43c949ef818e010c3c949ed818e23743c949eb818e1b7c18f49e9818e0fb418f49e7818e034c18f49e5818e1e9418f49e38c3e15e24f0c2f90af1277e3b7857893bb0c7c24180c693b70c7c0b980c693b30c7c42080c693af0c7c2af80c693ab0c7c3f3800093a70c7c0ee800093a30c7c1b28000939f107c0c849cd89be06424e5c1c30321272645f8190938f17840c849c580ba06424e1c85b032127061338190937f064448a84a8937b064431e84a893770c5c0c849b98322095c25449b780fe09824dac59f04c126ce37f8260936301841f149af90c20f8a4d6c3e707c526ae06683e293531e7c1f149a789620f8a4d2c18307c5268e1f187f30da526861f1850d0da5267e1f183a10da526760c8811b0f25266e0c887e30f2526660c884fd0f25265e0c881db0f25265647c82609327054c1304991902a09824c7c53f04c12636107826093171a1c1304989873209824c3c87304c126162cc8260930709f413049818dee09824bfc26100b215e24bec26110b215e24bdc57b04c125e613082630af125de13084ad0af125d613081990af125ce130863b0af125c61df826092df124c3c9496d8ade1e4a4b5c2490f2525a6361879292cf22943c949658ca21e4a4b1c2db0f2525863c9807d018d257e3c98877018d25762ce879292b71e4c37e80c692b31e4c07480c692af1e4c26380c692ab1e4c19f80c692a71e4c00a80c692a31e4c47780c6929f1e4c17680c6929b1e4c3b180c692971e4c23a80c692931e4c21e8000928f1e4c3f88000928b09841658578928704ec1304941900a098249fc52b04c124f60ff8260927719d413049398702098249bc0010b0a1e4a49ac14d000124ce4098000926314e4000492f8d060002496c0010f960c7a495c1bf000124a6000873f063d249e00087fb063d2496000851b063d248e000837d063d24860008057063d247e0008857063d) (q (ReplayFast.packedGroup 6 0xa725e3c0990d222f1a63fcb55146628d41454c7d88422b2c2d94a93968a2a4a5c5ca5917152e8650d872b17421062551c53707f60c2c05c81e902b60a0400c855b0faa1c7c352826b0c2e2a8c20484990a8e173c1b74c7b81b60fd43d487f5123e29da5bbcb7718f3299c5bc4a7d8cfe0dc254fc417132e266c4dc8a9f14fa16ac12f809515de065263bc4a114c7298c2a64a9985f6225c355862115312f0e5a28971178531d65a28971038e2b940f94c73960215fc0334c71946a28c452f858b0e5531be29481c901321da43de869111be22ac1648b7b953e2dec14e4a87839214a254ecbad030929fe4fe89fb13f227cc17d8a7f153a203412a8a890d562a1c4574c6d80a22b343ab4c6b9676041c374875497ab03545ea4c6995221214207818498cf24ec2c6875495271d2c5494a85932a2d2c4c18ae108062a12632c3df1616214a62fcb4b15d2317a631c69907f1318638d857d0205317e3d58adf0a21317659f8102970f287459d85ed088a27842d38b5118aa2e1c0c44c5b96762614274815c98b3200c36d4c57844a16aa62aca3114660782629c16111052f9e18c878c95530b245f581e902b60a0400c855b0faa2aa43528aa717cd31461b88c4f8cfe0b0a5decbbd0f1931365dd80089897103c5b9857497db0f6c5f6831098931a940824c478676026a5bac6a3053a2dd4622c351044a0a42621c6b711b21c725dfcbbf113131065a981e2987f1a440754c3d8526001c4dd4c3b8f5e126261cca311466194a612c57105be309260ec04f183930de61083c909f21f4a61acb5b122d30ce248819c9863114c36d4c25946228cc51a8a19184a1042613cb69184d307650e8aff0ae2132460e8036985f2a8c24c4c278bce309a616cb6b0d3530ae2a3870103f12fde5fb87d298531e8437084a0984f15545d94c25972217025efc5470812185c1178063013223cc33687690f7a207c5ef813309ba09a41e780a51431308e20b86a30eba0eb2610c46d044a0a441a88a690539307e5bb853707f60c2c1ea8a6b059128662188a1902212f260c58bc894f729ec2b34a97843a2a5a5f5cbeb04a12f3e5e78594983b2e8c12e4c1b913a240c14e4c1984d6305e2738672982b0c6426e4c138866000a4e4c61b139206d2608c769076d2fce5f9866e981f02dc606c127064127ae5ac89ea98170fcc2a581cc98130c642e64c07882e29f61d6875d14f92f365808bcc980b2d4c32b4c03863221d257cc9d715f12dde5bb8a690539300635b871c97ff0a243104bfd88be10225f1c61717c52fee12388a697f319343404bf7879213e25d2cba510a12fd659487ce97e71c5427a4a9395fe2a4a5f8c33b04fd2fbe1448129009a15325f6c129009a2092541cb4715052a0645588de95070e1c33c8a83023a2a025f5c90b04f22f3e0a58bcf047e29ee5348a7a97bf02643b48bdf0f792fa630b86a497b32f642a64be78c2e0dbc5f2c54708112f8e117806294f30d4453c809497c321243964bdf8a8e207c20481330c2e2f74117826900c52f7645e8b0f0bbd2f6e366873a97b301343d081290dc212841ed4a6387b604a40264a3d8676053a4f5c9eb146e28f4531819a97af03844264bd590a22f4e34a80c10a26238a5e8c6ed09312f3e08b87d2979b019c46b8bbf0cdd2f2e5b483f8979322d40f88605074a2a5a5e3c7bd0ed12f162488192978723944d6851497832d142438add0a292efe38a82ba977b0c643ef4bbb8866044a5cec9e117392ee657f818c976f08645dac7a1033e1b843c44bad975a247c3fa83f51536103c34a88e30a26030442880d50f412ece3d6897704ed2ec65808a45061e18bc15b88a30e62136c57989d713b6286a5d7c15d12ce085a5d6ca770f52036c54d840f0d2a238c28980c110a203543d04bab96fa22ba5d4c6950f42238c06a851310a203025d3c4f10d5609525d2c0d50f412e165c2891a97330c845cc818897472e5c3ef4ba190921aba549cb210f1d2a264948a8915252e7e57482750df60dd253fc2fb0bde0d7c27888970d56188453f4b9d8bb206225cdc9d312492e6642481a2972f0c6448d4b958e2a22625c9c63717230cec1d34b8f90920ca25c6c491096d2e2e2ec872a97131c540e04b878b9a2e1618c800e9707246c18c890e953b252c4a68575115e188454e4b81912e13c25bfca91090a103c0c24b7d9192081254bc1850f8a05d454b4b7b85220d425bccb750d452dde112829106a20f2427c87d296eb23a43074a7994f2023a5b9c771152d2a460518a90952b1f6c54a4b718c06208a5b7c08b10fd2db62d2828496d71c142054b6981de1efa5b3c4d1036d2d961a4801e96c70bdc3b64b61890205ba5afc83f0ab92d7611886a696b70ee404f4b59912216e25abc2a30e492d56214810896a70d6c0184b51918617a25a7c2cd0e8d2d3622a813e9697201c2964b49840619da5a3c38500d52d1606c87a6968712e40d34b418662004259fc9070c512cf618087749677211c2b54b3984861af259bc48915012cd60bc8a80966721145404b318aca2a02597c23b15012cb635a8a809657180c28f4b2995020e7c2bc4b279502021c2bc4a2f945e2a02592c4cd15012c8e0d98a8096430d145404b1f80362a0258ec8f515012c6e30c8a8096330bd45404b178ed62a0258ac47d15012c4e0b58a80962309bc5404b0f9502) (ReplayFast.packedGroup 6 0x2a8c6184de98cfe233c3a84aad8cfe0ff45564de78cfe0e426f2c67f0e79378e28b81f49bc3145c2fd4ddf8a2e01926eec5170455335e09380e519ad292e09384b51495286e09384191435376e09389189bb310cc0d08a4a9baf10cc07e8a1a95e710cc3608af29bab10cc1dd4dd388660f026e8c319016a2bca6e7c31905c9373618c87769b970c640504c93817a0ae46494dc9817a22c26e3c0bd03d526ee43e8799137525ee43e87fd12f5371643e820a9b8721f44624dc190fa17526dfc87d05892c462578201162136f62578713143527fe257849713fd36ee257817b15e536e625787109b6f12bc1194db5895e23426d9c33b0d8e27fa6d8c33b02e136be19d83b4937f16c414b89be9a3b16c42908d1c99d716c41828cea92bb16c4108895c9b5b16c416b87509b5716c417e4da98b621fb26d3c5b106fd36962d884569b4716c42614da18a3a0c9c4dd4d9f8a3a150c4ae492b8a3a16b44954d9d8a3a1fa46494d9b8a3a1ec45564d998a3a1b526cbc51d04b1365628e85f29b2714740914d918a3a218a6c7c6c9046a0aa26c6c6c9077a10ba6c5c6c9112e2a5263dc8af0ba60d7c0a14c8d915e174c6468c7a9b131c540068a4a9b0f1c544328b109b0b1c5426d8a1a9b071c5412789fe9b031c542e58af29aff1c543a44d7d8e2a05f26bdc7150bc935e611489be9aef0ec44df4d75923a26fa6b9c44912f535c619a8cea9adf04846494d6d8872324a6b5c501192535a628c8c929acf205c4ae4d6580721d426b1c6ef1559358602a8aac9abf1e8c5254d5d87062c426adc7cd143535660bf89fe9aaf15cc4ff4d55909627fa6a9c56d15e535463b480989a9f0fbc18a4d4d877a043a54bc8e3152d2a3e22c8a8e96ab2034547c38b151d30765a28c1c999f2d146674c61967e3182650cb6d1941319e59d8c66975f2cec5d74c2596aa30926a5cb69119935265b4864a9a8f2da42fa4d4596d20d826a1cb55051535065aa84109a7f2d543854d3d967e223269dcb5f048934e65a086229a6f2cec3aa4d359682122a699cb4100492d1e5a384ea9a632cfc38d4d2f96da11a25adcb5b089934b65b686ce9a572d6c3a04d2996b604c2693cb3f01052d765ae81ae9a4b2d441b34d2396a20782690cb510a05347e5b688e69a3b268c3354d1b968e050268ccb6d0aed345e5b680c29a2b2d044804d1396821dca688cb4105fd343e59f81029a1b2cfc14c4d0b96b60652684cb6d05c1341e5b686089a0b2d440404d0396a20e72680cb5110f133fe5a8821299fb2d541e24cfb96d2037a67ccb69097933de59d821699eb2d5c2514cf396a21a3a678cb690dd533be4d0878299db2cec4104ceb92c21de2674cb3b08c1339e59d854899cb2cec0ae49bf937e1c62671cb55015133865aa86b299bf2c040334cdd96a2194a66dcb69006d336659d818899af26fc4764a8d95d22a3266aca3916c2202a51dca3b16c61aa25f9cb4b17e5324e4ca8c92953f2d6c54f4c81968a320261ccb51187131565a88c54984f0b746134aa196962a825eecb5b17b931965b68c6495fb279457e4aad957a2ab2636cb6d18d931f659f8c7c99a72d6c3ca8acf09552ece5b48bb298eb26042438c749527289c5494cad995a0dca668cb6905a9333e4b88ae311c92fbe099881f0f7929fe219854e951b2d2c025821b0a21327657d8c9c95332a242788a990512061260bcb470e45329e5a38424997732ec18a86cd0e760ddc0b0818511062a2427889f913e6253c4aa8255194e15d25bfcb7f0ce61e840e484e70a52305c54686e1040a043c2508a7f07b62fbc0c24c7794b21f72546c7a1151a1b8463b8708999b0d0c1174ccb8f82260c62f4cc9889e1ef432d8690998f03740718102998b2bcc19d873099872d5407a4c7394561d9c5b48a5d13422ccc0a88c7298f709cc63d4c538d9a1cec1bb8c529983006465fc281197b056c496c1e917d72fac05c830b14d60fec496853699772aa42c187a097ab0c2c1ea4b7f8f422f545bf4cb98bfa32de0428cb5899632ce23d8cb18b6e29da554c139154729ac5518b77155124b65bb82c894ef00bc3398a9c975b2eb433984e713aa09aa54dca9b03092eb65d68184982f2e6c1354b7d96fa305c53b4b7d93a609aa54dcc7b081e2a6a53bcbad03092a3e5478a76995f32bc5be892d124932be49488af195b32b465780c710360c7a657ccaf0f261d940634caf800220dc18f4cad995a32bc0008559063d32be3c982ef018d32b60638159063d32ae5a38287101132a64c08b4512e2210c56b8514994f00843554ca596da096a544cb9b040a27544e985ef1192203454488ae994731ec54d840f03093286577827b08d1327e13a898f0f820dd25c5ca3514622e2a64ecb5b146e28c408f8b310e81326e2c1831496ef26e45bb4c99968e2022548ca9104a92a2e4ec89db0a752fce57480f1130607ba639c12d18e62fcc16a4b7396da11a44d4860898d331a40c2840f090a2dcc44b8575152a252c36485c304a92dfe0c289f913e6103c5bf8b731515325e1b483f8989f260c574876106d21bac0f78c4f07212f2606a8bc8992b2db45678acb11cd324e4af81de98c723046314c9195ba2fb2647c99d132e26d424f845c991b23242974c8b911219a44bd4c8980920dcc5b84c878a2e110a642c73311bd320e34887bc990325c40f94a7994f2))) (q (ReplayFast.packedGroup 6 0x28c45ee8ecb1cca39746a888eb00f2320c4dc8ec51bd53b2e5af8a31146e2f744af89f315122a046418d51039214a46148a631bde2a646a68d8d11d601e465b8ec51736254c4ea8c7b14923afc5228c1b18ae11b43328ec29d933b1c0718e5d1b1a2a046f78c8314c63544543ca8718513b1e553836f153a32d45f78e6f9cde2a02762cb311d813b0e4c2810719cd285e4c28e35820e33b2760c3550202376c60a841d164e275458f8ec1051e14f47158a171c693b0658f853d19493afe54e8c851972320c7374ebd946e28c459a8b5a97af127c6b04e3596222b0471a4a45948a2f5a75dc99f17a13ae61118a3e9d6f297402f8df69d6b27dc4fa8d8092b3394c47e895912ae254462f8ded13ee27d44f68925187e2eaa759cb770a6d26364c689911d3e2fb2758c049195a36ea757cb23147d3ab647f8d1a9d57118c7064af393e227bc5794c5f9b1a317c54a4ea9905628fa753c53717ee30843c88a5514f6318e4c38c629d4b25444ab8bff15213a8e5688b1d162e3a7c55489831d430d2c7084e9f986230a2532cac114ca0c6412080ae9d3b29ac6aa4bbd9a2e2ef46684e9b933e29ac5ea4e99944615c466d4e978ae2352a74ac76118f13a4e6088c830b9e2a041b78b7f17ca2f8a748cbff15212aae6248c4b13da2a4253bcaab14ed3a3e2c383469d1b2b7c6874e8b95ba384a744c1771c253a1e4a98d371a7a24e40c08b549d0b0a9c57a4e839bde2e9a73fcdef1cfd3a066258c4912962a4273fca951cf2362a73ecd4d11fa37b44a58bce9cf7248c4938e049cf3252c5ff4cb9990a32e46418d5116fd39de46c85e719e139d65788e2c9ce7250455c8d609ce32e945e94e6f9aa239925ebcbf9133e2f5a736cbe91512394c47e8951187e27b472e4e3d9c7a29a460d4c6391b2318a734cdef12ae25447344e6b932e26640da8645099d39a66c58a9513da2ffa733c957189625444f68c49152139960e48c190a52398e5ec8e409cc330047278c449cbf25445488e5312ae37b45d38a8917d22ffc2948bd89cbb394c4ab8ded1b1636345ff8a891cb7298c5f48e50937326e472ccc571c9f299c5bc4c8d88061bec53c8c009caf30c46148a6312ae25445c08e3f9c7e2ffa72ace5312b2255c4a88e551cae25644a889f513da075c27b8c8d186239345d34e578b8608f46f68ba713a13956729895712a2395472988fd12b225444fa89ed022a30fc6464e559caa362c64d895912ae27bc72b8a63185230c40568c531c9e323272bc95717fd274664689d10ba617bc0a149d193a2249272acded1529394e64d8c529ca314a46144e4f9bda3632726cbd91bdd392e6698bfc9c932c6c7054e47828e25e44084e458f663502721c597078631b2720c95712a22a6271fcdef13da2e9a5b8c95b12b232b40f68b709c7b26e46034e3b9c7625644ab89511bde2ffc4fb89f513da24945d38baa9c7725644a88b811522317e4f889ef17562492547c049087e1fd445785d3046a1ca43218a8e993f2d2c64f4bcd93422d445e64b7180922dc259dc5311676263c62f8c510ea938e65b48c1c96ab012421f87f5115e0d7c5aa4e37809210fc3fa85d3006a2a3a677cae916960d2c2884c6396d226d46314bf5937a049c4458bf4957f2afc43e832b19dd38d6532833b079602ba719cabf0a3a18c46774e31937a1c5420d8bf49c5f299438a86b9015d38b655f818f19dd38ae4de829517e938a64de809117e9389e4de85af17e92f065328569015d32865738ca0991f1a644a08c8e9733289c5a28b2313c22bfc59d85ed088a1eec5cc825c92e325c44c48bc0985b279c59e829e94c329846164e2592e22d143304b9f93222d2c5cf4e23969a033a710cb4d096530164ce8c04988326746204e1f967a251c3cd4e1d967a251c36b4e1b95d22d2c32f4e1995d22d2c0254e1795d22d2c1ba4e1592e22d144724e1392e22d1428a4e1195d22d2c0f74e0f95d22d2c2884e0d969628bc24e4e0b95fe2d143c74bb9968a2ee2704cb4515fe097251fcb4515fe129a5ceca2d16762e725a9ca3516a628fc3624949946a2d4c51f824a96b32d644a488b695f3251421984d315f12bf655d831903fa2bf2703c945095e03cc57c4e05809210fc3fa85ef16a9380e55d87150ce22bf2700c9450e2a0d3457c4dff9576149c57e4dfd928a1f0c57c4dfb928a06ec57c4b2b969a28c45954df992fe20643464cdf9342049c4008cde9bef2684219852519bd37d64d0831903f6337a6f9c9a10e2a19bc66f4df1934204dc66f4aa98f42067c55485830c712f263d08bc9033d326e3d08aa919352f6e1888bdb06ee119254bc311152e03042894bff830a2ffc2ba4c4b98960612629cc53030937be0c2828905f531260c2840f090930fe12a86c90ac210ba54ac2550d921aac54a4bcf84aa15840874c45988a0a725eac35905922f3c5ea4bd197a20d625ebcbd706b132de164844f196e22ac022492d85920fec5ea4a8195020b2265cccb9057e0b2265accb5042a04ca5fec133125a2ff265eccbd0b4207e2659c1f9187e32ca65fc26b0cda32fc1a18c48998309ac0318cc1107604125f4c26b17d204126f6c0210ae9315e62b809497d72fac285844e9bd7196c2274ccd8cda018c65f8ccc954719b44798098996332c4179866c9823018c6088a7694f71f4c38e8a7b09f12fe65fc87d29863) (q (ReplayFast.packedGroup 6 0x26645bd8e651cda38f443888eb00f221545f18deb1372007455286fb00f632346004e4d990635440e4852918b239346a881c90a522a747328a491d7e291460d8c2f16be328c56f80e310e223ac03c8ec71d2632dc552807b0b360e6c5fd8b891bb63bdc5b28ef51aa207242948a491d7e291460d8ca311721e445848a7918aa17b478582eb1cb1315675f8a45146628c477b8d2316ca11141ee8cb11802260c37d8c549deb11b462b8c291dea2c245f682c3131237946674f0f9cbe398c5408a63190635440e4852918513c36571812f13022f0a5bacab103d932965658d6896133bdc6518a3714622cc477a83411a562c247858ebf148a29245b786fb05d6329460087c716e93c2e70c898918522fb2646cbfb1e130d0477b4d4f985e173c1b78be516be28dc5188d4f039235446418f0913f228240eb8a0f150239b407188eb1d8e32346f54f099a9e07246a88c83185e173c1b78be51d92397c5358a809923320c61785cf06de2f9472f8a6b15013bfe2228bde9a9f30bc76485291e0e320c6a88d4f18423bfc7318c2914c5353e2948d4f18a630bc7648b5f1512275451b89d314622dfc6488115047a3c0c0718ec717ba27fc20e4c918a522a7462c8c2f1512324450481d7141e3bf47264c9196fe30bc54e8e651502320c5248ebf148a306c7648b5f194628cc4ea8a3713a628c46aa8db317f606f41aa8d3917ba043476384c10f6a3a4c77b8d2316ca11141ee8cb11802260c37d89b519f21e4429a846d1b92315c6148e190f763242731ca891e0a2e0277fca9d1e0e320c6a88e6516fe075c6148ed71dfd3c1e78389f91cc62a02783ca89170230a45318f0597fe252c7414f0391fa30fc6c6894b1bd93c064c08cce9dff2a046418b5f151228dc51a8a311b1a2e9c0718871155e3b1c7498bdd0fa2374c7758cb1088a2862775c943113e35a2772c9830f82385a773c6fb173e25bc00e4c55936a33e2726ce4d1b193bf654e8e6516fe2d7c51b8a3101c623ac7638cb7191b2f74778caa517e20d52764cebf148a29244f9895f13da28147648ef1055e32345318e9f1db6215477e8a631306263277ecc2f18363bf4553836f17ca2d7c75f8a45149228cc51b8a311aa2320c5408999132e2dec72e801d01c621c403c86fb1d8e2f8c4dc8c0117ba0f741a08c550fa13bf60e4852918513bc676489f3140628144af8a9d15123bc464d8c5313da37bc5318e9f1bda255c7714ef19a9a3b547788efd13da27cc7734efd985e3bf449e8eeb1dc93bf65248ebf148a306c4c789f31dca298c76d866511723bb44188ce69de3316474f8e570392298c6a88a9919062a046178bf7184219944c28eee98ab2fec690498d93e62ddc6148529039235446418a811dc23b6c45c8c9b18a627b45448e1915be36347718dec991b2a246f78a991b1a3904553836f17ca2d7c54e80e310e201e46468efb17c607244c18c58991b3afc5228a9d1946292451b8a31191a2a745fb8c21117226345fb8c21117204bc553836f17ca328c5198a37146235445f18bef17ba1f445fd8c55085a17b46908b65199e2fb46658e9e98ab35445fb8c210f222f945198a3118aa349422283dd06f22d947788aa2931b07246658c58991b30bc5408ec71d26306c6418bdd1aa21f440e48bfb0a5231646148adf1de63bdc5b28ccf17da1eec2648c57191a11b445c8e189df72a9c1b78a9d149228dc5188efb185e2fdc53c898d1dee0aec5c48bdd17de35440e4898318b13bee7208a9d1502320c6a881c9130631624c6cca30f760d044c68a7a9df328d45188a590e553bde5198a311a4a10b46904ef5946628c42f687bb1a493bce0978c871dd21cdc70c4ef194f630ac4da865517953bbe0838ce69dd7263c5318edb0cca33da607cc0f1c113bb65318c9b154e0dbc5f28ebf148a2a745248a351462383c70b8ad115c22b5456e86fb05d62f6c72c8a1d1dda320c5408b7b1cca2aa46008eeb15453bb66a881c90a5230a2775ca590362074c75c8c0d0d5d3b6e75f8a451c7a3b6a772ca491d7e291460d898f12be2a6477281070f823ba470b82c314fa339a774c2eb180d3b9e5fb8c21117219945bb898f15122e047728bff14c630a429481c91aa2320c5408ee11c2e20c46734ee58cca263c0838ce69dc330bc5fb8a491dc13b8e76d88b9130627cc52487c11852385c29481c91aa2320c5408c2f17ee3b861758c7918893b7e47e8c9b18a53b764f98aa706de2f944f681c91546326c49e8c53142e37b276dc9f318422fdc6148c2f0a523b665408bc7978e072276bca631bdd3b064f68a8917022ffc6148a62977f2efc6904ed593aa2e6c71bcc7b1246249c4948e369da337bc6148a629d93280450285c3015a3b247688bf7184219944f98aa712be2d7c52489d5146e28c45cd88eb00f229e476a8bdd16623b046f58c831aa207242948c2914c637bc54c8d4d12a63b0c63d4ed597ee038c610866513e62a9c1b7895f13aa2e6c5f78d51039214a46148a631bde2a646a689531d8631ea769cb2d1d813b167628bdc9da32a246c68c9b18a627b46f688fd1b1e2e6c4ea895318f63b2e5fb8c210cca3b2c4ba810719cd3b3e5fd8dd5146628c462a8ecd9a420a9c57b4ecb97ee30843328a169d9327cc553836f17ca27b45448c2f1d92292475f8a45183627cc553836f17ca27b45af8a9d146e) (ReplayFast.packedGroup 6 0xd2c570882716f22aa453c86f501f2335a766cdb718123b346914ccf94d62d2c4ea89d31b6606f46884cb5953a32d46a88c8313e62a9c1b78be5140a326c76a898f14923afc5228c1b1a9e2d5c5af8a33146e28c46678d5113e62a9c1b78be5140a3b544c78ae91a9e2d5c5af8a49146e28d45188c2f17ee308445c875910522214305816d17c62a8c5ef8c2b14f6386464f8a2314321ed46128ad115ba2a6411c8cbb14f1333e5408e411c7a298c0fb88b9185214a46678ebf148a27cc6a88c83150238f445c8e4114c629245bd8aa706de2f945028c9b131e353c5ab8b5f146e28d4518875910522214305816d17c62a8c5ef8c2b180238647518a2314321ed46128add047232ec4dc4ccf9cda2b7c70c8b6f199e2f8c76787d100f62f74763827b15661d7c4dc8d3d1bd62cf45ae828f19de2aa265ac1c91cca14a465a8d4f185e2fdc6148c2114c622e46ed8a98996b30a453189f31502320c5028ed5131e353c5ab8b5f1512275451b8a35146237bc54c8c2912aa32d476a88291a9d32d665881070f8228640528c09182a2f7465a8e87131e353c5ab8b5f194628cc518875902da3a4c70b8d231a420b0c4638b651bca3c7a743cd8d15be332c55982c30e6e29f46ee8e869d9328d45188a1919613c7e5f68add1c29376e0b68ee49c9b28d45188e4c999f3afc5228d5119062a0471e812f1c8229245bd8aa706de2f945ab8b5f080a0b8c11086f3072e333c6008aa31d8e26e45ed8a2314b22cc46ed4cbb897e2f6c5e28341147d353e6a78cbb1e3e26ec64d8f1f12963bf46a68def1bda298c4fc8c29154e14a41b781c917ca35446418ec91dfa3c7c4a58d4d1bda27e44a88d5119062a046178bf7154e0dbc5078a0911fa2d7c524887109820ba42cb8d8f17de37ac53c8ef119393b265f18ec91a9e3bf478f894b1a9a37b44fc8951150230bc5538a0f141237bc47e8cbb16962d7c7708d251a6a363c3e488eb18063bd24ddc95114923afc5228c1b1daa263c49d8b090cca17fc32e88e11b823ba470c8e171596367405880f1187927066e08951155e2b7c6ce8e19151a27044dd4d2597ee298c78a88b91a4a2a8470c8a7b12fa26245ed8b21118e3c8a692ca4915a22b8456e8a7917b61eec50e88c71a493a5674a8e189e3f3b245448e8314c63c7c7648cbb1a9e3bf45448e8314c63c5433288b911fa2f3c76a8d511242320a78fc1c90a5230a2765cb7714d62a02490c98f11fa2f3c5448ba719ce3bbc67b8ded127227e441884e91c2e24847708a809dfb326c6294cbb99763bf45318f19839214a46144cbb94923afc5228ec918363bf45318f1510aa2d7c5448d51190632ec77e8a631d3e353c5318f151aa23c6476a86651d9626145844ecb9a9e29247648d511e323b546178c9b18a623f45358bf715122e9c78f8eca9977173c7838cbb06de30c44cc8951132e394c5f288fd1cbe28345048a0f09ee30fc4758079003a37ac4dc8b6f154a2c7c3448c33143e383265dcd5119063b246a78efd14c63c543328a89150227e465d8c9b18a623f46748c9b18a6353c5318f150cca252c6f68d4d1daa26145844ce9974e2f3c6f68ed512a633a40f68939142d3c8e2648d249e4305446a54f1f89ee3c7461f8b1f00f229e2765cc9b18a63b2c6f64f1d9936314c47e8aa706de320c5af8a89146e28c45068a09141e13dc61f80e311d62fbc6f58aa50d12166c6198b8917ba29c450f8e0c9e3715c46a04f199d9230bc64d8c5311fa29ac553836f17ee320c5af8a49146e28c46a68bcf129637b45068a09141e13dc6c780e311d601e45f78deb14f22a9458f8a1f0d12166c6198b891c1a29c45ee4f1788e61ee472c4ce994c63c5433281cb19cd34965198a31181e3492673cce712ea33a278acebf148a308471e8bf7185230bc29481c91aa2320c5358a809dfb292475f8a451d92353c60d8b5f153a2a247208def1d06398c6a689f9141a28245078ed512763bf47648d4f1bde353476a8a891d0619944c28b089dfb11b46108bf7185e2a046418d510392316427b8d8d155e23ac03c8efd196e315c5b08aa5163e367434488e118662c244be89931c1a0b646004b09927633da6a7cd4f17ee326c6298a6b154e0dbc5f28c210f223b245af8a89149227544e98c4514ce2de45848a63185214a40e48d511e2a353c5bb8a6b17ee3b245248c4514ce2de45848a63185214a40e48d5119062a0461088b91dc23c4278ace9f1e12045411e8a7b1aaa3c0c5fd80e310e22fbc5f18bf11dee2a8c5b28369130e3c4e4da8bca9e23260c638c0f11c2d2fc64f08d5119062a9c1b78be516be275451b89d31462162c5ee87d1083a0d546e989ff17e231c45048a0f088a2a945f182e91bd531565fb8a49188a299c5bc8c2111722b7c4c18a8c96132fdc61088b914d62a9c1b78a891d06398c78781151dfe2b7c4c18a8c9dff2abc5f28b5f153a28dc51a8c590392354407188711dd62fbc5f18aa30b163bfa77acaa51bd53c2664d8c53154e0dbc5f28b5f151229244ea89d318523a7c2948115047a07246aa8f0317f621c403c8be31e1229e26edcb2303622ef2726ca1915453c3e5448def1cc6075c6c64d4f985e173c1b78be51d92353c51c8f0f1a9e2d8451c8ec9153a2a2450481d7141e04547268c2f0b9e0dbc5f28a491d7e291460d8b5f153a3c1c54085291862)))) (q (q (ReplayFast.packedGroup 6 0x298c6148e9f0a5207246a88be3190634945048a0f09ee3b3c3e8807b154a37ac309882f11d629e45f78d8f166231ec695893b157635a2692cd5114d62a9c1b78b571dfa27544e98b9b1bda35546a68ecf18f6304641488850c1630ac53d85711821300e6a7809d17ee30843328bdf129e25344ea8b9b1bde353463d893b1ad22ad44c281ed09d234da65accb5039214a46018c2914c5300e601898317be25446928cb516fe2a046418cb1039214a46a7881d1d2631545248ebf148a306c4af8b5f1946398c7878b8715be30a45f68ef31785300e65a8bdf12a234945bf8a811a9e05b462a895f16ae13546598c0314c63c5445c8eeb1596260c70c4c0396be28cc51a8e631e1e28245078a0b11d634fc65b821f18062a9265acbdf12a234946a88c8314d62a02692cbdf1a9e29246178bf71842311453388b916f205b404e8d2515962fca692cd6912ea31c262aca491d7e291460d8bdf12be25344a88d4f16ae2d7c51989d5146a28c45cd8c551a4a07245bf852915023b5c63d8cb51d2605b404e88850c163294659846d18423c546008a630ae2398c5048a0f1a86087c6048c031a422a941a08cb70c26315a65ac81d1a9d3b5e6a68c291dad34d65f08d4a9a4b25446a88c8314d62a0278fcca3146628c46918d21118e2d9478f4c5597be353c6178a6b17ee2a9c610836f17ca20740b6809d194a3b546a68def14c630a42948c5517be30bc5fb8c211a9e05b404e8ca51daa35346f78c9b1696257c5ab8b5f1a4a34d476780fa98ab2f8c0e44ca59172263c49d8ca51c313b365198a311d9939b65fb8c210cca29ac553836f16ae28cc51a82e3051a34dc53d8c2b16723c6a5efcd4f1dfa23f45448bdf179e39b462a8cb5185e173c1b78be51cba2f7472b4e5d9a9e2f7c77e88fd179e39b45448e8314c6315472e8cb5185e2a044fc8b7f1922354272ecc831aa207242948c2897bb045472f4cb595123a0c5318efd11fa29ac5fb8c29154e3c2474f852906de29ec11e81c917ca30fc6a8855101c62a8c5f8cbf117dd315677e88fd17be2f3c7368a891d06298c6a78f151172315461785cf06de2f9465a8e5f03ae30fc56f816d1306386265accb518aa30bc5408c831aa207242948bdf15123a0c6148a62996b2a245ef8e8314c63c5445c8efd174e353c4fc8ded02da3b9276fc5c117f72e4469f4c559dfa23f45ef8bcf1cda2a247418a631a9e2d5c5af8a3313aa274c5188a6b18522a9c2948c5506de072461f8be5021a075c6aa8bfb1a4620745f14bdf93e62a745448bdf185e3b7c5ef8c2f14923afc5228c1b140a27b44f98d4f196a0abc40e816d17ba2a9c1b78be51d7e291471e8e5d11722b7c4c18e1897bb2a047498c831aa207242948bdd1852298a76fcedf1cda02b462c8e571db13bee56f8d8c97bb05b46a881c90a522f7461088b91852298c77d4bdd96ae2d7c75f8a45151228dc5188def1df6363445c80e300f211b47638c5717ba1f446e98bfb1d923bdc2a8834118012f7e4f98aa706de2f945028d4f16ae2d7c54e8a89149228dc51a8a3117ee2f7c4f68d4f196a0abc78e4bdf9dbe39b415780ad18b23a7c0e48a631aa237bc6c6881d01c601e45f18bdf17de29e42a88bdd14f632343e84f1d82da2fdc61088b91dfa2a2478e8c2111722b7c4c18e189e3b36347728dec9e3317045c88d409df72d2c5af8a891bde363456f80e300f23bec70c4edf9a9a37bc5318b5f149227cc4f68a0514023b7c64d8e9f18a6170c6f68d8f12ae30a429481c91aa2320c5408c2f17ee038c47580791d8a29e2736ca891a9e32d476a8e6d1d06298c78c8f1d185e173c1b78be51dfa23f47368b5716be2a246a88c831e0e30c43ac8be314d62a0472f8a09141e13dc61f8ecf11d601ec77a4f1d9dfa23f45448e6d1d06298c5ab8b5f149227544e98a6b17ee30a45538e9f0a520dbc0e48be51aa21d6441488850c162f8c6158a7b0ae2304461f8ecf00f2355453c8b1f1e393046553836f17ca2a8c52c8a1f13aa274c27b8d551ba62eec7268a711a9539b67368a01140a2a745448c1117ee27cc553836f17ca28145ab8b5f149228cc51b8a311aa220a472680a5181230545ee8bef0eb2182c3da8be314f6335c53c4c11839214a462c8c290b86298c6f78d8d10522fdc5ab8b5f149228cc51887590c16038c475807914f629e47628c111d920d045df4e6d940a27cc5ab8b5f153a28cc5188c2f1cda30bc64d8c5313e62a9c1b78a0513da2d5c5af8a89146e28d46a88c831502255c72b8ded0b8636343ac8829193d39b60e48e6518b22a042e18c830eb220a47498ec91d9b08e476680a4993f038c5ef4ccf98123482762c9f3154e0dbc51b8a3119062fbc7628dea99af0d046904cb59dfa23f465a8d4d179e37bc4f68a631bda255c7714cb5951232d47418cd7199e32d464f8c9b199e30bc2e7836f17ca353c76a8829154629246a88c8313f22a045bd8cb51e0e14a475f8a4515123a0c5318f151172263c3ac88850c1605b45f18c2b1802386452c8ad115ba2b7c5ed8e6d118e38e264fcd51190630bc2e7836f17ca397c5358a8099af07242948c2914c530764638c1c999f32d476a8ccf14d62a247418a63185214a40e48d51154e0dbc5248bf7188a3c5445c898f1a9e2d5c5198a35141a283c50588850c1605b46158a7b1c2e386469f857101e2) (q (ReplayFast.packedGroup 6 0x2a9c1b78be517ee308418e8bdf153a2a245248a33146a316474f81c914c635445518def110a182c6158a7b1a7e15c45118a59154a1a5c4138acf15962adc5578b8917c22fbc6c68cdb1a9632745b28b6f1a5e29e2736cec5146e2f745c38bf11daa261449d8b5712be252c4a68c2f14d62a9c1b78be517ee30845448b8113aa274c5ff8d551b66298c6e98a7f037a30a474f8529039235447268e6d16c22f8c6b48d151a4a2adc3f28bee97e32d5c4a58c2f14d62a9c1b78be517ee30840fb8c9b17be3bf447e8a33146a353476b8def1bda14a46188a63141a283c50581c909ee287c6a88d8f155e3b3c5ed8b1b17e22abc61081f714922c6c6878ae715b2391453c4bf194f616a46158d3f02c61a5c6198b951c1a29c47264edd98562ce62098be29d9f2b8c6874e4598222aa2552ca59146628d45188c251a7e2d8434b8d69172a25143ee4ec5970e2f7451b8ec510523b52762c94b185e2fdc6108efd11fa353476b8ded186213dc6c78d4f955e3baa5c3cbdd185e2fdc6108665170e24ec4c28cf6970f2f744a58a37185e29ac553836f17ca2fdc61081f717be3bf447e8ed51a9a3b5c6f68529186228340e484f71aa2363c5578eeb154631546874965849a351262acbf718422abc50f8a6b154e0dbc5248c4515a22b9c53c8c5510aa25944e48c7898ab35a45b082b317de3b365988a5f0a7a38a472ecc331c19304650f82d903622e0e7068b831d712f7651b8c2f14d62a9c1b78be517be3bf447e8a89146628d45ee89ed141e282c7418bcf14c63b546148e9f0a5213dc0e48c3f1aa230445ab8829110a182c5518c2b14f6287c61285711a7e29644138be11cb930466178bf7126e30825eeca37185e29ac553836f1dfa23f454489d513a62f7451b8c2f14d62a9c1b78bf7140a30445ab8ecd0eb220a4442860b14f632945318a99130a281461081f70cca2f7c544895312aa31542e18b87039214a46148a631bde363463e8d4f18d53b365ab8a01140a28dc5358aa706de2f945ef8efd11fa3b546a68def1bda298c6148e9f0a52170c0e48d8f1d9a3b546a68def14c630a429481c914d62a9c1b78be507522f8c6178ed51a9a37bc5318c290a5207246a88c8312aa254c5fb8c2103ee29ac5538efd11fa29244ea8c7d03021e045478deb156225046878d6115ce002c53c85f71d893b3672682390b822f146db8b911d9a287c6178ed51a9a37bc5318c290a5207246a88efd11fa363c4aa895317ee30840fb8a6b154e0dbc64d8a3313aa28d45a88aa516ae104c61584bf1c892a964a38af5151e39245588bdb15c6343a766cbe3154a3b32608ca031402281451b8c2f17ee30843328bdf1dfa23f46088d4d1bde37b45318c291d3e14a42e181c91b1e35447678b391db93b3e6178a6317ee30840fb8ecf185e298c6148529039235445358aa706de2f945fb8c2117e22f8c78c895512a630bc5fb8c2110aa07dc77e88fd1492275463e896d03021e040da8a8f086a2ac47628c909d9f3b3c63e4c11946e30bc5fb8c2117be3bf45448ed5182226145fb8c210cca170c74f8a631dde2a62608cc11185e3b544c28bf7184219947774c119bda24dc6c64bdd9cc636cc5d38bcf14c606f476a8c291d3e345429481c91aa22f745ab8c1097bb30bc77e8ded17ee308433289851ddd39765388d4a98731324607cc0f187132966148e9f0a5207245c3ca2317ca35445518e4d18562964357857117c205446a54c55944626145f28c21025e2a746518a4918b23a7c0e48d5117c62a8c7268c2b14b21abc2b88be119b62d941a084c914f22fb45728e14954b30bc76a8d4d1bde298c614852903923544641895512a62fdc61081f714d62a9c77e88fd1492275463e81810f022a3c6f58ab10bee3242767ca1f185e29ac553836f17ca30a429481c915462fdc6108855146a28c44b6849b11ee2aa45b78b13043228267068a5f0012374c0e94c919922343a78ccc2f17ee292478c8c4497e325544a981f71dfa23f44ea8947151e3c26558894117ad251e0c08c7c926f26140fb866513aa339c67b8c7d126e13a449c894716a93b0e7618a9899232b9c53c4f199e32161c5338b789e3330bc5fb8c2110aa29ac553836f149231140da88f7086a299c5f78b7909fe20cc53c4ef999ce25a463e4b3997ee30843328a6b154e0dbc5198a351dde264c6738a7b1672108c61582df0ae23c6477c4ecb83623ae277fcc7d1a9f24e40c081ec946f30bc5fb8c21117229246228ee11e23299c7888b78996b299c5bc4bdf953a2f7c4a88cb5146e353c5e38bdf12be398c5318eff1a9e2f7c4af8d5119063b2c6484eff839214a46144bc793f204545e34d4f946e32d45ef895f1a9e3bf45448c2f14d62fdc553836f17ca3bfc5318f0918523a7c53d8529022a08f42a881c91e06354455180e317e13bfe5ef895f196a28dc6178a6b154e0dbc5fb8c211cc63c3c08a8efe946f2f7c51b8a0914c6254460181c90a5230a2504ca37196a2f7c4af89511a9e2d5c5af8a9d151237bc73189f91412283c5408c831aa2072462c84f71b1a20744758e93196e3b3c03d8aa49a572a045cdcc2919062e6c2944c039aa2320c5358a80978f2a045e38c58973735440e44a37996a2f7c4af894b129a353c5ab8b5f1dfa23f452489d5146e28c45cd8c2f14d62fdc5538c2106de2f9440e809d1806) (ReplayFast.packedGroup 6 0x28cc51a86651ad234dc5b0883d1d923b7c6594f1f984222143058cb3180234fc52c8571104e2f840a88d4a93832abc746883513821a826dacb57130a320c65889511d7e29146518a49146628d45188c1b1b6a2d5c4c2893b190625445198a35025e1d644428e93196634fc34b821f172a30247648f1f16c229dc55b8d689b6b30843ac88850c163a4c6598c011a7e288c52c857102c61a5c4138db5172a2f843ee8e9914262d94264853b17da2d0c56e8ef3190126ee5c38c0312a228dc4fc8a81190635440e485291852298c6f78b891dae3b544c2893b196228345ef8ebf148a2a2452489bb16123c1c33288e1008e306c50f84f708da37746c68aaf1a1e36741598ad115ce2d847638ecd18ad300e5c3894b15122e045ff8a63146e254460181c90a5230a25c3cb89146e173c1b78be517be3bf447e8ebf148a2a745448a49146628d45c38ed5193a287c76189ed141e282c27b8e83187e298c78a8855126e2d5c442860b1dfe26644cb8b7b1cca0d1c6008d5115462dbc52c8c2b1a7e15c469a4eff980607242948c28926f24dc78a4ec395123b0c7418a63146e173c1b78be51cbe300c0e48529185134d669a88269d872e2464e8b4b146e2e1c76a85cf06de2f7c50285c31d862d5c77f8a63110a182c7908ebf148a29245bd8ca518013c8660181c90a5230a2761cc9d0b86280c5028a37170e3b545c48bdf1dfa2a247618a631db62f746f689371b193bfe5ab8a1f130a3afc5228a891bde2a647628d8d020e320c6588ec90d5e2f8477f8c21110a182c6598c0114b215c47904eff92aa254c33281f71dfe34da761ca1f19462f4c5448a35146237bc54c8ec51d86363464180471b8e35446588ddd011231f40e4896d093614a447b8bb5176e2dbc5898a08993b28dc5c38ed5130a173c1b78bdf1dfa23f45448a33146a3c1c64e8b57154a27e44f68a0f1416326c7418a631e2a19940fb812f11721b447458a491d7e291460d8f1510aa28dc5058a0f16ae173c1b78be517be2a745198a3514621d64442860b19c626644cb8b7b1cca0d1c6008d5117c6100c61589b91a7e17241a08ccf043d338e60181c90a5230a2745cc3f15be383c677809302ce20c45548c290a5207246a88c83150226644ce8d3718fa3a2c49c8bdb16e228741118b15126a338c6158d3f02c62f146db8eb91d0a382a552ca370b9e0dbc5f289d513a62a9464e8b57146e3c1c5c48b871daa173c1b78be517be281459d8a05193a2d5c51b8f0717122e1c76a85cf06de2f945ef8ebf148a292463f8edb10aa22143058c290a5207246a88c03154639346158999132e2dec357834718022f8465b4c7f96ae261475f8a451492298c7208a991d8a320c6588ec90b8202943578b911b6230245f08c1b0eb222143058e93196631fc09788b91e3e3b942e482eb0806396263fcc211dd230047728a2314b215c41618c7f1a96379453a8b9b1e3d2cee59d8a6317ba3b0429481c91c9a08e46dc8d12954b397c6888c0309ae2dfc6c14b3b951237bc54c8d8d12a6255408387c119961cdc59d8ddd1dfd32de5b78cb69d2f296474b4b9b91aa28ea65bc571144629646a54c9d946e3c1c64e8a8913da3a0c5318f1510aa27e45ef8e6b1502320c6a881c90a5230a264eca37170e3b544c28efd1512327451b8f0713e628dc5ef8cb71db621547358a81173532767418ba714c637b478a86651ddd32de5c38ed5130a3afc5228a4914c62a6465b8c1b1dd23b941618a7d1ddd32de76a81070cca339a5c4ca371712254465b89f91502320c6a881c90a523b5c76a88291712254451b8cb713f22a046418d51039214a476b8ed5151230a45318def193a13dc6c68aaf141a250c5ef8ebf148a328c5e98a4918362a942368c21113e35bc6ce8ddd11c23b3c6878b0917da2b445738ad91326315c5da8c1118012a9633289851611327665b8b8912a228dc4fc8a81190635440e485291dae3b54783882913753b4e55b86bb1ad132de5c4894b1dfa37b46a68ed51052252c5448b8117fe298c78a8665130a2c2277cc4e918cd2e2651b8bdf15122e1c76a8b8913f227b47418a631e2a21544148e6d1502320c6a881c90a5230a25f8c43518692e2651b8b871daa20a45c44bdd93e62f725c4cb891aa207242948c2914923afc5228a37170e3b545f88b891aa2306c5bf8a9d1cca24f45ef8a8914c637bc7418a99140a28042e1895312aa363477c846d142e17fc47080471b8e37740448c7d12da06043c081b511ee07b465b85c5086a2ac46cd8c3d1d8e127c4198ebd1d26315c2a08ed2971328dc5c38ed5127a2f7c77e8a8919063b145318f150cca21547368a8113e62e9c50b8dec9cdb26644cb81b49df319940fb8ef897e328dc5c38ed5127a3c1c4c78bf114c63c543328cf697e3292475f8a45183624f454c8bf11dd2285c6288ee497e324f43328a169d8b2a247208e8313e62a02783ca9d151230c462c8e57039235446418a8113e63c1a5c3cefd11fa35345e78def13e627b45318ded17bb255c6954a3797be328c5e98a89149230bc5358bf7184207dc51b8bdd170e2d5c7628bf11daa39b45068a0f14162e2427b88850c1629ec64e8aa706de2f946a88aa318562a946128ab70b162fba64ec1c90a5230a45318def1b1a2abc7678d0f17da2b445738ad914f230445da4b899416283c5ab8c2f14d6))) (q (ReplayFast.packedGroup 6 0x2f6c0d88e0918263a72720cccb187d25be5c485cf06de2f9451b8bdf1dfa3afc5228a89149227cc4f68a0514060abc0568f0712de260c5108c1b1c82298c76d8bdd117221546f68ec11dda363429480f115be072470c8d5115462dbc37d8403190639645408b7b1cd630045ab8c7714b217043578b9117c23c6c6688c2b06822ce2720ca491d7e29145c48a37055e02b4783896f183628844c18a03140a27cc5ef8a891c8237bc54c8ec51b1a2f746418adf19963bcc45c87371b8230847748ddd0b4625b46418cb1146e2f7c63b85d90b8202945c88c091e3633746598b871d2525b6600896d16ae16a42358ec91cde3a4c11c808d16ea303a4b6c5a311ee25b463e4c0f971a33625c3c271082623da4b7cb89146e02b478382af13e63afc5228a4912de15441d48b57170e298c6078c0116f634aa5c3c96f16ae0ea426a85511d7e29145c48a37015a3c1c1578a03151239046f78a991d8a3a4c6c68bdd19662e1c51b8ccb0e6e37745ba8b92970f300461088b9199539be2e7836f153a32cc6158e6e981f28b45448efd13da298c5ee8ded1b1a2b7c76d88b914923afc5228c1b1936173c1b78be5130633bc70c8a8d1d82100c2948e5903922aa45f18b1906823c345ed85ed181d25be5c489f317be25bc5318edb17ba21547368a81190635440e485291d8125be5248ebf148a306c5c48a37015a3c1c1578bdf15323b146418d51039214a44b78b871dd125be5448def1b1a2b7c54c8e411ba625bc70d88f7081a03b44de8c3c9ba704946e085a311ee186c2c385c518792e1e51b8c2915120abc5318def1b1a22e40568ccb1e0d2e2651b8efd11fa2a246178a6b17ee2a9c610836f11722f945c48b871ba62e246178bf7184222e45bb8a371dfa2a244f680ad1d7a3a7c77089831dc638646f68efa9d7b28dc75e8a21015a280c5028b8716ae2e246178a6b154e0dbc5f28bf7184222e409781f7153a2a245318def153236346658c59039235447268239171a29fc5ab8be51c9a02946048aa31aa228dc66e8be3082630ac0468c2494ff29ec2d4846b18562f8c0468b7519b1374e7418c3f14c630a429481c91ba630bc5318c290a5207246a88b5714d62a9c1b78bf7184222e451b855109aa29ec6158a7f022a3a7c7708adf1306386253fc9d513a6355453f8f1a9ba72a8c6e9811518063a7a6e9ca3713c22d5c53589d513a628d45188d551ba6297c3ee4f1b946628d40468f1a99bb328c5198a3116ea33745b284c91e022fb275eca37015a280c4f68b8716ae2e246178a6b154e0dbc5f28bf71842215445c8c9b17be3bf4544855109aa1d3c1d48a7b1d7a30a474f85291dc207241a38d5117c630ac4b78d591bda363456f8e1913122f6c2f68b929d7b30bc5c38a370aa229ec1d4874f09aa02b45ab8b8914d62a9c1b78be517ee308442a88b903ee2f7c54e8a8914c637bc54c8d8d1d7a28dc0568a03153a332c62c81c917c62dd45c94ebd985635440e48c591dc22b7c75e4d5996ee3b8a4b7ca891bde2a646c6896f15be386a75ec34712de386a5c9ca2d146628d4046857119b22e4c6a04b7592aa254c51b8bdf194617b463e8bed03022dd47674b87971230bc5358aa706de2f945fb8c21117228dc77e88fd15122e1c75e8b89185e28dc0568d5914c63a7c4c1898c9ab328dc0568b87171230bc5358aa706de2f945fb8c2110aa22e45248c4517be2a745448def153236346658c59039235445518d59146e280c5028b27144230bc5358aa706de2fdc5ef8a33146a2e2c2ec8a59047217043578b911dae2d8c13889cf18553b5e5f08c2110aa23dc5b78bf51a962c343088dbc9ab329ec6ac8a37140a30bc5fb8c2110aa29246228bdf146628d4518808d0c0e28642e08b911a7e35045b1877d11ee11cc5bc4d599ab230aa75ece83174e30fc5318c290a5207246a88aa31d7a04546018e9e9d7b28dc4f08c2f17ee308442a8a6b154e0dbc5248c4517be3bf44ea89d3146a28c46aa8ded1ba631dc53d8d591856181c52f87dc98073b8465ac98315be386263bc9e1146a28c42ec8c769ab309c447b847318f1273e0468d3e970f2e246178bf71842215445c8a49188a28dc5ef8efd11fa2a245c389ed022a3a0c61f8a631d3e2b7c77088f71c36273c63c4b87971230bc5fb8c2110aa07dc5248c4514d628dc5ef8efd11fa2a244ea89d3170e02b47418ba7187e35645318ded196a30a429481c91aa2300c5b78a49185e2fdc6228b611d7a299c5878b7917ea11cc52b8a7a980706d44b68c7c970f2e246178bf7184222e477e88fd15122e1c5c48c2f18063a7c4c1898c980728045028b89185e2fdc610885503ee29246228bdf153a2a245318def1532363465a8ee118b207246a88ebd036a25b463e4b879d062e9c61f8a631bda332c74f4ebd96de30bc5358aa706de29245fb8c45086a299c5f78b79166a3af4239810114f6295c5fa4b89985e2fdc61088b9146e3bf45448b3f055e08f40eb8f0f174e298c6f68e9f1dc23b9265ac8f70b0e32d251bcbdf1d7e29145448a33146a28dc5c48b8712a2300c4fc8a0f14162a046418d51196207242948ed718523b54531893b130a37bc4dd8b57138226ec5c48b8712a228dc60189f91502320c6a881c90a523b5c76a8c291416283c50684f71b6a3c1a4e0cd8d155e27047838a1f1e3e2d5c4c2893b1906) (q (ReplayFast.packedGroup 6 0x26142c6893f157a2abc4ca8ae3123e32a40958dbf1b2236746cd865d106a34dc6488d0f0e2e1e2c76d8c8a923f2b8c4c2858d127e247c557894b1cd634dc34f8e130fee36fc6d388351c3d3b6e4d28e229cd72abc4a585ff008e369c6ee8e1e9d1326045718e889d5b2b641868eac98df31bc7244e0b9c1631be1538a3e9c832e8c51f4c2d994e305c04b8c2c9c3f343c69e885d1c3d2e266df88351a1d2a3632381d308ce2d4a6fccad9093634f26efca5d0afe337a4e2c9a5138a0acc3058e231bbe37e2648c93b130a1d6467b4c779296306463b4be1890e00ac7124b8f8eb23bba717cac11c5d274e52c89d29ce339c47834ba1970239c46244c779752312a5bfc3131ac133963908ce4947305a46114a8795aa33ba783cc49152127fe7078f158c8a384275fce7b1755274673d89d09ccf2ea47334ce5851a3392739c00b1ce52a86615872119c93b866098e0897f711c46724a31936e38b2607cbb308e6299c6114d3f9bc634ba63cc74b1c11283e4db8e7499d722046754a359302138c6404c5595ce0c740fb888f072e34bc5678d0e954f26f461e49d588e60cf461e49d3825a13246684a8988e60da467d4ecf8b2e20cc47b4c7198e230f2651cac901e203fc64589c518793386390865519c13b2e5118bd315a22b8456a8add18ae2ed47658bec9ad7250c4c18e191c2e2b2c0788d6b137a30f274ac65d11c237046ce8acb1c313c0e35d8ab71b392e165c28e0a980f1d846034bdf95d2199445c8ced10621c5c5ef4e4f988a0bac7274a498dca23da76ecbe51dba354277ecb610039398652b8bc7965a38c2787c72119d9398e0788b789da7250c7694a9d9c1e20c469b4bdf9c1e2b246b94c2f930a3c460838d3692df25bc7888a6312a230bc6148529039235446418a6b150128de3728c2a9e2330bc788896f12be254451b8bdf153a398c7878bc7155e398465a87371bba3a32617c96f17be30bc5fb8c2103ee3bf45578d0f185e3c4453d8a4917ee311461088b91e06261c77e8e9519463a7c64d8bdf03ee25bc5578ecf12962a245c08a37022a2ffc5ed8b1b12be29ac4e989d51aaa304c553836f17ca30a429481c9154635445108ae715b229e455482191d7231543dd846b17c528ce2228cd8994725bc4af8c2f146e3c4453d8a4917ee311461088b91e06261c77e8e9517be07dc5578ecf144229ac553836f17ca2a746518a33146a298c5f68e63141e282c08a8c590392354455189e118f22d5c2d4846b18562f8c69f85ed181d31e651b8c2f14d62a9c1b78be51e063c4453d8a4917ee311461088b9130e3bf474a8a9d022a31640e48aa313c235445058a0f18f221545ef8a33146a28c447b861b16c2299c5bc8a5f0dca074c61585c10c0e2fea607cc0f02c531e62398c789d2b2b7c74a4efd9e2230bc53d898717ee308445c8a49188a25bc4af8a371e1e3bf45318e9f1dc2385c0788a6716f13c0e6178bf7184225bc7818aaf1dd53c0e7818a63185e2fdc61088b91e2229ec4b7895f146e3bf474f8eeb15962a82781cc2f17ee30844b7895f146e3c3c5578eea9e2325bc4a58951146e2f7c5448b81153a3c4464d8f03155e3afc78a81f71d9e27fc7838ebf1e2a07dc4b78f03155e2f7c56f8c5c9e0f3c1c5e38bff17b62bfc58d8151145e173c1b78be5145a28d45188a8719062a0451c8b7f154627842ec8a5918ee2e843578b8f08de3832543cd51150d27fe4b78f03155e3afc7758f149d7f25bc7818aaf1e2228dc4af895117be3afc5228a9d1492298c7318bc713fe25bc4a88f1112be298c7318f03153a28dc5e38aaf17be07dc74649ff98363ba465a87371bba3a32781c96f1e22257c51b8f0f14c625446148529039235446418a6b15013c464b7895f146e2f7c4ea89d3185e29ac5fb8aa718420dbc0fb8be51e222abc7758f03185214a40e48aa318ee08e44ff81151d1a3a7a781cc2f17ee30844b78f11155e3bac5ef81f71d9e29ac553836f17ca22e451b8a2d12be328c5e98a9d1492298c5f68e63022a3c0c51b896f12be298c731811517be30bc5fb8c2103ee3c445578ecf19462fb47758a6b154e0dbc5f28a2d153a29245b78ee118b2072455185d914b231dc3578be119a206c46484f03996a316461881c9154631dc11c8bc51a1e2b445738ad914f23b2c5da4f11985e2fdc61088b9149231144b7895f146e3c3c5318efd1d3e3b847884efd9dfa2a2408a823d1e0525be544896f1d06298c5468b891c823c1c4b78a37022a173c1b78be51cbe35446418a6b15012a360e48529185139065c48a8912de3a0c5318a491d7e291478a88b9146e3bf447e8e41151a27e40eb8c3f15be398470c8991180231bc6144a8d8b9e0dbc5f28e5f14d62a046418d51039214a46144e619d7e291452482eb0df63982720ca8912de3bf447e8a37174e39046f681d7187e2b7c64d89f9145a2e247418a6314923afc5228c1b1e2a215445c812f0b9e0dbc5f28bdf130633bc5468e1916de100c6148aa91cb214a458c81c91aa2320c5408e6b16ae3b6c5ab8a2d14c63c5478683a917b630e45f14edb9546296463b86af17c233445b281b11c2a2f6a61cc5ed18713906544896f1d06298c78a88b91dfa23f47208983146e04345168a8912de3a0c4b08a6314923afc5228c1b1e2a22e44ea89d30f823b9470782eb08062b4456e8e591936) (ReplayFast.packedGroup 6 0x12ec61c80471bba37e45f28be90a5230a44a58a1f17ba32bc54c4bdd9e0e2f4c5f68bb504462f746e58b9715ea39225c7cc59153239c26f4ce05153206047388f0717d2316460c8bd30a522f8c6148bed1cd61c1c47f8de90aae29f45c74de99bf231f45618ead0bd629f46f484771ddd39ae50f8bb504462f746e58b971cd5370e65789d11e022f946e18da91b863c045f28c4b17a635945f28be90a52312c65789d112722ac44c289f9188232bc54c4c4198822b646b88c770b1a30a46a88bed1b3630245ee4d9b9b36163456c89391562261461b866503ee35a467b809d1a1d30de5a68c830b1a265456c893915622af45a88985186e14dc6f58ad915622d4447080471b2236746ee8d0f0192267c7114deb954234dc67b87210e2e30ac4cf8bd1002e29ac4968deb106a1a844bd89c51b39366e6cd8aad11c21a846b68cf7013a343a6b8cbab152136a67028a9918962fa45e9852918ce31046b24c6789d226145d58a910b1a2abc6338f0d1bba011a737cdf51c5537ae78a8d0f1bd62d3e5af8d2189c23482620cc4b17a630a46208bec9b5b37cc2524dc3995e27444c28f0117ca252c25d81071b8632bc4a58f0117ca2fa46d68caf13a22ac425d8c39008e37746fc8be517d214a4614894b13f2287c5a78d511cde32bc6d44e6f9e0e2f4c7378bec9b5b316454c8e709b87381454c81811ce23c1c5f48c5917a614a46148bed18822b6438388ff1b860ecc6d28dad135e2a0a6e1cc7d1bf22b0c68d85eb1b8629f46b884271ddd310650f8e6f976a088c7374da993c624e45588c3911c2366c5a68665186e14dc0238ddd1b2217fc6d4846d16a230ec502899f1c462f446208cc7148629745738bf91836338462b86470c2a2cbc6fa80a499c317fc6d586651842119c670827118552d3e5be8bad1d7e2492780cbe51e022f945a78be5184a396c6128a81184a2f945f48b4517ca2fa42948b81151a04bc3fb812b1b7e308461b8da31b2239445718b41156220d469e853716a226044fc8c3b12d625a4663899f090e2f447118d6317f225cc6398c43035939465ff8c2914c52a36571898117852d1662c8ba095032e045f28a8117d214a45a2812f186e14dc4fc894b1852298c74189f113de278c5028dd1014a12544cf8bd114ba2a32540cbe5150239447448cad12a6262c5474b4f97d214a47688d8d1b1632bc73d8b4f16893c067808be518062f945c08d5917022f946588be917c614a46918b449ab32eac5d0894b1cb635643fb812b1b7e197441a8be90a5230a45318e8313e227bc4928c1917c6254c4c0892b1da20a840bb81811b5a353463d84bb1dde11dc4a34d5993023a4a780cd8b17d214a47688bab1b1a32bc73d894b18bd3b167628bd09a472ac45718d231b7e20d44388c609a472b8c4c08bc2980732bc4e88c031a462a645488be90a522d12691ccaf18062b8c6918f011871348e08384bb195e26047028a991d1205dc0c08e710fee36fc60c8dad0cba20d45f18eef08ee31f257bcb0114ba375a5a7c94b1852298c6f78c5e9e0319746df89811785396e4a789551cb638fa6b2cba517d231625d5cbab168b2ffc6148a62951b15fc5464e5197fe298c5f48e50984b30946a88ae3168a32bc4e88e7b1806359465789d1180639ec780898a9acb381454c8e8902ee1fdc6df895d106a197427484bb0302339c69e8c7d1aca2d5c5598b5f169e2fbc1348bdd1b96302457b8d229a371c1c68d4f018fee36fc32e8c3912b9300e48f8e1f1c0930965be8bad18322e8475f892494ff2bec6c34bd792862ad45eb4a3988da315c5338a389c9b0ea44388c7d126a3412505c44513c2282c66c4cc3811a330a77dc58718793a8656a8ea09317262c7494ceb8b0e33aa779c98f12822ad41c68ef31ac130765908c1c99df2b546774ee3974a2a5a5d4cba91b153af60a88c0096ef2ccc6f94d6f80e2227c6b74ba99752312266ecab11ac127e64fc8c831aa22df45d6892519ba3afa543c983150d386e5da8bd29e1f261407b8f0e97273afc4924d2b965637ca5bacebf124933ee4da855119f539be6378b9717b92a0654088fc9d930bac2628c3c9d272b8c5e14f1187ee3c425c3c9850f8232ce1fb8e0e99bb30645d04cb198322e82779c665128635a43bd8cf6975f24f41108bae9a970fdc50b4bfb930a33e45d9897917f525b64b68d4a95af2b5c7794ce196ae04b42338c0119c230aa4b6cc4d1c193bce4218c8093e7081c13a8e9093fb0fdc1c68e9093f71ba433e8d9e9503326c6294ce5930a3392550c98516ae119c5504c2d890e138c7124daf976a2edc6d78c4718593c56687885d1a7933be1a58f1519dd27e62e7836f17ca27e454089fb13fa249475f89f317d214a25d5cbe90a513afe75f8929175527e671d8a6318522fa429449f3970227cc4a8894b18522a0453189f917fd3b1652e805f0c8d27ce4f98a8112ae30a45318e3e93e727cc5ec8e8296732a6475289f713ea2ce254cc9f113de2ce675f89249e37155c53e8c90953b199445c8a9c9b83260c41a85571b8229f454e4eed8eb233dc0da8dc7011138fe71f8b809d1b37747464ec19682343a5eec7c91a2930e64c28939020e12ec69b4f11930a24e47884b8593c211142f68b8519b13c3656c830d1a79387e7448dbf0cba260477c4e6b95ea3922637cb1b18dd3b6e5e28df0923f))))) (q (q (q (ReplayFast.packedGroup 6 0x25ac62b8a391c22049439b8dc91bc602244e1896f08da30844f889ef1b02190462f8a9917023124783836f17ca2fa42948edf190a3b2c4c18c2914c6257c62187c11b6a25ac51c8e11058629f43ac8c50938738dc4e189f91e0e0dbc5f28aa3184232142ec89e31aa22fdc40e8d2f15de2bb45028ec517dd270e71e82750b2e186c47b8d2f13863bea76fc8c11842317c6038edf0586379c2358f1e9dbf25bc783836f17ca2fa42948c2914c6257c62187c113062d0470b4f1f91b22eca628c96f1e0e0dbc5f28be90a5230a4531895f1886041c1fb8ce69b6b25bc783836f17ca30845228aa313c62a645c08c4913e227bc6c0864117d214a46148a6312be310c6e88925164e260c6f78d4d18be11b47658db516ae176471b86e9170e31447774db5944629643ef8c2119b6184475d8b011ab52f364fc896f18423c1c1b78be517d214a4614846d18be315c4b48c75184a2b8451c8ba518322fdc4cf8bd1178a3ae45da802306960f0c75081250e6e36946f18c99158a273c68f83570bce2f8c64289bb13823c1c1b78be5154615fc0968a5d12de3c1c1b78be517d214a46148a6316be2ccc5e688c700f239fa4e0c9f113de36ea4ddc96f13ee27d46dd4ed597de231c13d8e7e939f25bc2368c2118be315c783836f17ca2fa42948c2912d228e45708c7516e630942238eb91b923a845da4b639842317c236896b05e2315c63a8ee297272da475e4e798e2e27146b94f07984238f45354c2597da31245c08c2515323c1a61fcdef1b1a362c61f8b931cf13b5e54a8b8b9b1a2a625eac94d12a6310a5bdcb7b133e2f524c6c96f17d124ae78289d096f729a45bd4d23990a29ec5bd8e229ab327d44f78bd997b23c12601c96f18322e845ee4ebb9d7627e2612cbed184a31244fb89f517022dd2547c96f0c820c6c6c28c4713b6305c6c04c439c7e2a645488bff1d9327dc4fa8b749d2338fc5c98a991d2125a60978e3d12d23b243fb496992d2321c39b80f113062d0470b4969825e38f43fb89bd187925ae4fc8c2117ee11e44cf8bd09c37386c6244e5197262a647404dbf964a2c8c546cd8b17da3122494c95312512d164b78c211c7a29ac1b78be51cb632ba5c9c9f713ea2e4a494ce3f1251317e4fc8c1b14863aee5fb8eba9293299c5348c2318352b0652b8151145633424adc999132e133a4dcca79137229aa55bc6bb156e30d2523c9f9148e29045e88bd516f62fda73ec95112ae39f2656ca1f07a2295c0a88d44995332a45da4dd392ae374a627cb4b16d2313a4e2c7590ef6271264bc98716d2325a74bca2305be3a5a677c98319dd35be4a18aaf1add31e65908a2718f12d566568b549673256c59c4bc195822f02717c9e91c5d29964f48a6493bb27744a44b5393ba2d4a5acc99b16b129ee53d853697ef2fdc29b4c7d90e231f2765cc291d952a764c18a9c977b11e45de496d945625b25efc98f17bd3b9e13a8ee694ff2c0453f4de9965e37a25c2ca2717092a264c38a889c870d5c7214e77930e39da635c98518d531062f38c409813264c6044c2d930230b2787c93d1e1d2f864c38be093a728a44e94a35890e28d2754ca1d1d513a864c18ea098df28946374cdd92723372781c9431e0539863428e60987f30fc62f4e5596963952724ca251c9130fe61f8928953332bc54c4f059e0a2e0260bc9e713d2305a540cc251e0e30a45f64c25929630a45f68c4a983b2da460e49f993f225be5a0896e99c313246414cc795c205a45f94c3f9b1a25344a98c3f13da37b275cca1d162a3ae26b6cbbb1826296450e8d450f6628fa4bdc283099d2f6e5708e109907231c6e54c01886a133a753caed17a139f66f68ba697f326042438e2494d729ac5fc4c5398a639f2496ca6b125a3a9c74d4bd594d62f52642cc01190938f671e8c849b1f320c6c74d5594d635526d9ca6b1b6537b66298dec9937326c5ed4d5794d6355a5e7cc83179d360e5358d829c4729ac4964c3f990630fa60dcc1b19093af66428c211d7937ae6428151180214f453c4a0f9222283a61bc57f1be53ade59b8eb6981324e41718cf69b3708647064ad793022b5a6d6cdad1a2d2ef65978a55177935c671b892494ff2cdc53f4c418aaa36a61558c6c9a5735ec6954dcb964238225f8cab900162fc2735cf0917c52fc657787b517e12e3e2f68e089cf715541b48cf09463061c5184f1b9c1a0ce451f4c679c1a1bc46a24de988f238165928d169ccb051465a4e678b5217e45d94eab943e3aaa4e8ccaf13a132e65c08d6517a631225fcc92d17ee14da644c95512a61c1c6fc8ac315623ab46444c3b93c2277c5518c7798ee30647384a4596fa2eb44928ebf18322e82642cc85148a27e45fc8c3a990723f4629cc9b18a532166428c831aa232e47328e669253249c49189291c09370e7808be5195e27446e18de918ce37a46e18f0117ca312c5e98d6517ca32bc4e88f1b195e39ec6258bd312be2e3c5f28ba518322f8c5a08939130a1d6467b4f1b9e362f945f4852918962f4c6148e6b17d9319e7028a9918ce312c5f48bd30a5235946258bd3185239ac5f64bdd96fa2eb45c94f1b95b22fa42948c4b17a62ac45d28c291832298c5f18bff1522163478d88711a1d2e3e4ae85fe9bd3370c65789d1130a3c045f2894b0976041c6f4894b1b8632bc7808be517d22e3c65789d11562) (q (ReplayFast.packedGroup 6 0x20cc2828c731b4e2f8c1bd8e4295d72db4662823d18e2308462f8f170c163c7c2c880751bc6369456d8e3d00460f0c68f8ac515d632ac61e4da79b4a369c4df8d1d1506035c2c389351c392d4e5a98a1893db378c03a4af19e0e0dbc6108c5f08da2bb45788c57023e2fba662c96f1e0e0dbc5f28be90a5230a46628c251b6a2a6465c89ed16fa2a8c71e85c3015a3c02662c96f1e0e0dbc5f28db5153232e450f89f113de33142de831b1aa62df455189e3164e291457f8c210aa62e3450d4a4598de170c72480ad15e92e3652e8eba9b6b25bc783836f17ca2fa42948c291b6a30945c68641148a27c44f78d80948b25bc783836f17ca2df45f48529185236d46128b8d182603ec3208eb5148a2f8c5a58d110bda231c6994d1192de3c1c1b78be517d214a46148db5184a2e3460980fb0c823ad45a58d1112de3c1c1b78be516fa2a8c5f48529185236d46128b8d154e190454d8bd3172e003c60980fb0ea60c6c6238eb5143a29145f18b4b1aa211144f08cd913b212fc1ff8db31a7225bc4f389e51e0e0dbc5f28be90a52308462f846d1642305c6938bb516be172446a87e515aa3a8462b8cc917de1cdc57786b11bc6341a648ca5d166e37c2505c96f1d6a244c5108a0a9d9725bc783836f17ca2fa42948c2914c637bc73f8d8d1d9136d64b48970971b25bc5be8f0706de2f945228be315462fa42948c2914c637bc6a68b951d722e344f889ef12be27b454c8db5124a36046a98c43173a049439b891317a636946ee8ca3176a38dc7658c91118e32246c64db592de308462f8db5190a301c54c8b8118922f4c783836f17ca2fa42948c2914c6257c62187c113e227bc6c0864113063a847088bb515ba3ae46124b8d92de3c1c1b78be516fa2a8c5538a4517c62e5475c8be90a5230a45318b8d13ee27d44b08ec91d6a354c6218b81122631246518bd318e22ed475082c3088225bc4fc8a7d12763b2c5be8f0706de2f945228be313062ba45518c2117d214a46148a6317aa37bc6a68bf7168a34dc38b84e916aa2af455a8aad191626946dd8bd0971b25bc5ce8bd3171a2df4783836f17ca29145f18b95143a2a8c6a88c2117d214a46148a6318be11b475d8a5d0afe37c45698b0b165e2cdc4e78e091daa315a648cb95143a30847048b0b1bbe3aea6ddcb331bbd2e36783836f17ca2df45518a4517c62e545c68ca31b763b2c4b78f0706de2f945be8aa3148a2f8c6108ebb0afe2e545c68ca31b7626ec75c8a1d130635445f48529192224ec4a58c4b17562f4c5da8bcd15aa2a1c5918b2f1b820b0c7048ddf14fa231c05b8aa11a6e362c3908aaf1e2a343c6158b4f199132464b78f0706de2f945be8aa3148a2f8c5ca8b8d194636ec61089bb1d7228745f485291852298c5ea8def188632444b789830f82308462f8c071c2e0b0c53e81251b462364783836f17ca2fa42948c2914c637bc6a68b45020e3c446178b5512e60d3c0d64c91990a36d47408bd319222ed45e681250e6e2c8c6d28ddd1c1232244638ed6938325bc4e04b9d98923a045c08a989d9725bc783836f17ca2fa42948c2914c60fdc1c68c429947287422285ed13c2336425f8bb89b7725bc4dd8f0706de2f945f485291852298c4e8892b1ab227c46dd4b95984232c600b8eba948b25bc4c18f0706de2f945f485291852298c5228cb118e22e5462183f719220b0c53e87591ddd3a561788eba99230fdc5538ee4972b29146588c71071a2e541c6893b1842317c6488ee911c217fc4c18ae91c7a386470b8ca31d292e561618a7d19212a9e6108ee918bd31c64b78f0706de2f945f485291852298c6f78d4d13a224ac6ac8ee793ee38dc4924cb1984232c4642896f1182308462f8c0713063c1c1b78be517d214a46148a631c7a11ac78f85910a6a379c6e482831dce36e46218207016231c2773c96f1b92308462f8c0713063c1c1b78be517d214a46148a631c7a3b9c62182071c2e03c45534db984ea3b92658c96f1e0e0dbc5f28b7d148a2d445f485291842317c2368cb1055a13d45e28b8d1b7226ec6be8b9515363b2c4a4896f1e0e0dbc5f28aa30bb229644f08b4b1aa230845f485291852298c62f8ee913e62fcc6e48089173a30ac76e8b530dca3bf42794b9d811a34e40868b9c996325bc783836f17ca2df455185d913c229145a889831aa230845f485291852298c62f8ee9196225bc6108c5f1dd23c1c1b78be517d214a46148a631bde11b45c08e831e0a31241038eb50c823b2c0eb8e191b1a1cdc4388aaf1d1932c676489f3129232c40788b6114e2162c70b8e9717de372476e84c10112186a658c96f18423c1c1b78be517d214a46148a6313e63a0462f8ee9130611b44a480f11c2e1cdc6e48de3011232c45708ecb18ae39843204cb192de30844a48f0706de2f945518a5916a235445f485291852298c62f846d196227e452c8c2117ee317c2368d7d172a398432384f318ae2d4c2cb8e9916ca29447538d2e996312946588b5f10e2165c2608e7f18ae2fbc4b58b310d0a3812658cd511e0e0dbc6588e9918563b745244cb19842317c2368b6512d6315c5d6c2ab18d92df64b78b7d175a32c45ba4a4592de260c6108f0706de2f945f485291852298c6f78d4d18be11b44f889ef12be2a644928dd11b02310c5228b81014a19043e08c491dbe32147658db516ca) (ReplayFast.packedGroup 6 0x14d46e48bf31aca32e45e98e509a532bec75b805f0fa234a270acdb5136a25241b48e150aa22f2a5cecbd31d922e7270ac075190e38525c5cb8b1d952eb652f8e309d8338bc6c34b118c2a3aea6aacc210ece3aea683c7b51a0d308e5c08d8b055e274250ccdc5007d331642f8df29c37386c6c54b7794be15fc5bb4db592de3c1c1b78be51b6a331450c8d6519722f4c740cec91d0128664b78a19198a308c7658f0706de2f945be8be90a5230a44a48d55184a26045718b11190e379403a87f91d8225bc6108f0706de2f945f48529185233146118ecb143235546128b111bca1fe44a48c5f08da2c7c62b807910662eb2760cec112de27e46108f0706de2f945f48529185233146118ecb143235546128b11190e01d43fb898116fa2a8c4a48bf71c7a3a4c5e88c711c3a32141b489b313aa33c2638c9f912de30845fb8e9317a23c1c1b78be516fa2a8c6118be90a5230a46aa8c2518e227844c08a5f143233147658a1f1aa2298c08a8b9d17a63af44b78ae31302252450f8f0706de2f945f4852906d226cc69f8e0d176e2b5c2398f049d7b321475e8e0d16822edc56b85d915821fdc6f28da51842252450f8a2f1e0e0dbc62f846d161a29b459a8b2d1c1a2fbc62b846f1912261c1b48555136627b46504c899b7a32141568ac09b4b13d46d285571c6232242c58c4317de2abc0718b889d83308462f846d1d823afc62b896b190a0da44d98a649d8327e46108bf718be11b45e885051d823c1c1b78be51842317c4b58615181e3212760cc57106636a2532c47319e13afe03c883315da34ba6d4c0791b512c4657189811c292e265718b891c293c16643807519e134fe4d98c2118be11b45b7853d19e2315c03a8aed00f234fa749c96f1e0e0dbc5f28b7d1546308c6108be90a5230a46aa8c2518e227844c08a5f129228646628ecb143e28bc5318c5f16022ccc2828e93190e379403a8557022a3c145d88b111d7e24944ed8a651ab608646fa8e0d0afe3af4607cbe308d6303a588cb0115c628bc5f28aa31aa227944f48b111aba37c475b857f17de2f8c55986f31d812ec65808bb098e325bc6628ecb1b6a3c1c1b78be516fa2a8c5f485291852298c5ea8def1a9a2d1471e8c711e022584621891f1c3e2d526aac96f1e0e0dbc5f28b7d1546297c6628c231d96287c5178db518422fa42948c2914c638f457f8b1b1aaa3aec5998d6d18422df46628c231d96286475d8f0706de2f944a48c5f08da0bc47768b95190a315c5f182ab0aaa0e5c63687f91bce11ac78f4d6d947e3ae4704855314ca275c4f08d6d12de27d475a8d53112a377c57a4a6595ee356c6fa8a6500be37fc6ae4d5592de2c6c57f8f0706de2f945be8aa314be33146118ecb143e28bc6da8be90a5230a45318e3d0c82304c75a80091e0a370c4f08d8513b611bc6aa8e0d13ca27a45368d5c93db27b46784a19984228645998eba9433308475d896f1e0e0dbc5f28b7d1546297c5b28cc518463b2c6da8c2117d214a46148a6318be38f42368a19184a2bc464288c10bce2f8c62b8ddf0afe30dc0d18df10c8226ec6518d6d9e0a370a578cb1b14be287c5c98e1d1c82383250ccf0706de2f94610802b09c628646424c2392de27e450f8f0706de2f945be8aa318422fa42948c2917ee2c746118b6515e22d9458e8a1f1e0e0dbc5f28aa3184235b45b28a1f1e0e0dbc5f28c2118be11b446085e717c6315c4638dcb0c8230dc75d4d6d990a29645c98e411c1a35b40044af1984a00ac6428a591726387470686f11a8a1f7c5f38af115d62d94783836f17ca308462f846d0b6a0a6c5f18abf18ad2bae5e884e31431308e4b78c21198a08f46388c23190a182c2368c5f15d6315c5a084f7173a2f4c58e8b3f143e3c1c1b78be517d214a4614894908e60da478f8591148a304c7128c251dda3ae451f8bb516860a1c2b18da6948b25bc662823d18e230846118c850c1625242398f1f1bce0a0c03a8c8708da317c5758c57165a14f4783836f17ca2df45518a5f168213dc5ce8bd3163a287c6a88be90a5230a4004863f1c4e38345b0858b043227245f78ca916be13046128d170f762f8a50ccc7317c52afe2e48d1695e327e46108bf718be11b45998b2d17a20a6c62b4e1d9842002470e8b331d75390637883391c82351261bca5d165e30da712c5351b8e01d464389851c4a1a7c6734eed984223c475d4c2393f211b46108c5f15d6315c662823d18e226145fb8b41163a287c783836f17ca2df45518d5114b22e4c4b58c4d18462cb470e80090c1a18fc7138e0d1a32345c5b0858b04321be45af85c917de33245308be301ae29043ac8eed036a2f444bc85a315e21e1455f4e1d9726296450f8a2f18422eec6a28cd10c223aec57b80731bed313650f824d1d5631346a24aeb98422bac4d08eba95d725bc4fc8f0706de2f945f48529184213dc5ce8bd315d62edc58e8a1f145e2df45518bf717a22c0452e8b331c3a25bc4fc8c2117ee2f444a48b330a0a20cc783836f17ca2df45518a5d17d214a427b8b9d17a62bac5da8cc5047a31c4614860b176601d46438de318ea3104612859704462f8c5ca857f1db631ba70ecebd1c1a2ec63178bb1187b27944f48d8695d727e46108bf7167e3c1c1b78be516fa2a8c5758c85187a30844d08eba987b2f444a483c300463c1c1b78be5050e))) (q (ReplayFast.packedGroup 6 0xa0c6e380dd11ee313c5a289291c7a36d444f8d9f01ba261c2a885c51b420da44da8a890b22368c5648ac70bc6322c38b8cea989f26a46274dc7930e36d42a88b45125238f44de889f1b3e26d42e28da1151214d46e383690b22368c7388929168a38f44fd8e349ce325847748f0706de2f945f485291852298c6f78e71125627446c685c3197139c6783836f17ca2fa47388f0706de2f945f485291852298c6f780ad047a2a52738cd6518b22f4c7388c491845368e6d1888112523c1c1b78be517d214a46148a631bde35346da8b4512e625045aa82a1035a24cc5a08cea937b36d42a889b51c7a26f46d08a891bce0a0c29a8d951b2636444c38929168a267c6d58d9f12862d047818c93003a2b2c55a86e5189e30144608e2108b936ae6da8551136a38f44de8da11512379c14185911b56368c1b48d951b26261c5a288810b0e00746bb8967136226bc67e81ad180a302c4b9820c9903121c6404a739a2e29cc6964ee99842317c6da89831dd235ac1618dd317ea321c342896b1842317c7748e1512d224a4783836f17ca2fa42948c2914c636d45a28e3d1b9202246ce8dc91c2a38f474482750f8202245fa8c870d0a25ac6108c5f1dd23a3c2c38a5716be00745ab85051af22dac632863f1776288c6684e89937a36826cecd9f1286081c6ce8f03155e2ad44de8c3f18063a246d08d5114ae2cb45f7811f1a2e18fc5dd8a2319a235145ab8571146e00726e9cde7190a236467d4d6b9842317c7748e1512522d1471e8db91ad6367a5facc870d0a25ac6108c5f1dd238545a589291b6a2d1471e8b610b8a1d3c44f8da11b3e295c5968bf51cc203c42c389611b7209d46e9841509ea12940928b5f1a2e31945928b6b137e2d9c6a28a2d1a25321e70a8929168a38f46438d9f1842317c774846d18ae39443e08dc91292161c28282ab1af1321e6108c5f08da315c70a8f0706de2f945f485291852298c6da895f1286227c1038f031b3a2aec5578c3f180635445948a5712c6321c5f78be3184a2cd43f28d55118e2bfc5148b211c1219046098eb51b0e1d4c4f48bc11a4e360c3a2813d13ae2a3a744cb4512523c1c1b78be517d214a46148a631bde35345aa8b25164630fc7448c2492533c1c1b78be517d214a46148a63129a24a26a3cd47142a3522643c96918e939462368c2118be315c70a8e3d198e26f46d04b8b9e0e0dbc5f28be90a5230a45318def171538566108c5f1dd211045a089831c2e03c44a44d6b9b6a38f444f82071ad5359e5918ea89d9f2c7c75549c985e228a466849638b2e258a73dc9871cf5258e4a48f0706de2f945f485291852298c5ea8db5168a38f45a089631bc61c0c1d489c91d9e227c2c38d6692c725241ab82ab106631b24aec6f11a892e76783836f17ca359465c8b9c9c373c1c1b78be517d214a458e8b131c352bb6576832d1c65313e6da89b5184225241b4846d18be313c62b855519e21644783836f17ca2fa42948c2914c62d1471e895d1b6a1544610894908da317c6278c570aaa26d41b48cf100ea378c6f3828310da250c44f8963168236724aec92912ba22042c382ab137d258e64a896313960072627c9491b6a26d46278f0706de2f9470a853d1aca32e45e98e509c2b38544a48db5136a313c6438bf3165a3c1c1b78be517d214a46148a631bde35345a28dc51c2a25246da89b5189e2c4459689491dda2c8c54d8d1712f635446014eed9e0e0dbc5f28be90a5230a46124dc59b8a3bb46ee8d171a322d7c37c8de118062f546a88be316aa332434c8451192e28646824aab9b6a186c47b889f0b0e2aaa5e8cb451c7a03745e84de1965a3bb46ee8d1716be25246da89b51e0e0dbc5f28b7d17c61a6424f8c9700ea37846804ddd929236d4783836f17ca37747658b7d093e2f8a765c63f1b6a26d44a48f0706de2f944a08b7d15e62f8c76586991562358a6eec0051b6a26d4783836f17ca2fa42948c2914c6300c61f8eb117c61a6464b8075168237746f08e4c9b8b3c1c1b78be517d214a46148c249ac7325c6e28d62990f3c1c1b78be5163e2c8c6b28a9697a301c44ae4a9b96463c1c1b78be50c7e00146098c3315362f4c6b28a2518de0ce4706497b9b6a26d4783836f16be13fc2fb8bef199211cc2a88a89086a035c6f3897a962330845884bf3929236d44da8c4f1c2a3c1c1b78be517e63bb454b8bd11ac92fce70a8bf3129236d44da8c4f190e308461d8a5b1d7530ee5928b2d0b92345c31f84a5129236d44da8c4f1e0e0dbc5f28e31187637dc5bb885f180212946bf85c319a930066b28bd3153530ee6108eba990f321c6da89b512923c1c1b78be5174a359460c8d5117c61a6464b8de7050630ec5af803d023e33245f7847301ae3002643cbd318922e047284bd19e0e0dbc5f28be90a5230a45f68c69967e13dc6344c3b964a2cb468b8005186618fc6098f0706de2f945f48529143e13dc70685c3067228fc5404c4f81e2313a4b7c96f1875370e4b78dc29cb725bc72d4c7792de31da65cc96f197135964b78d649d6b25bc75a4eb192de3ac2579c96f15e537464b78dd0997f25bc65f4be992de2fa26afc96f1abd36264b78d889bb325bc6ec4a4b92de292a6a9c96f1aa527e65e889f8998325bc6604d8192de360260cc96f18312fce4b7894906d236d44da8f0706de2f945b7853d19e2) (q (ReplayFast.packedGroup 6 0x267c4fc4cfd94d229e45fb4e3f92a2255c71f49ab9b32165c1ab8c6c95db3ba46cc850505562fa465e84d50dca35d44188aed1356148c6368cc10f6a217c5fe49b79aee116c4db4b5b966e2d6a735cee91cd62a8a576caed197a1fac67e4c6997ae3ba271ecd9714d223046108ebb163b2fc46224c639b2e318a5e8ca551dd22ad449f88f1165e351427a8df3169a35825f8ca6716f12b06004815f15813a967118c2914c63a925acc9f113de36026f2c9e51c0627c46c04d1d965a34626ccc31d1dd1365e3c88ee8925321547744b4584be3ba2576c6d11dd138ce1f08ee89bcf03147744d7791723ba2555c5db1dd12ea60978ee898ef07dc7744d278cca3ba24f3c9e513ce349a67acb27140231ce60980090c822cb456082191d8135be5138b230f762e6470489d91b0219025bfcadd13122f0a4b1c3c312c535ce6098c6e938b26544c2866519ee34dc6b48717138a35ca56ac98f15a92ae655c893916fd2d8e3c8866505c62fea6aac83316f135c64e88d711ab224ac71b89f11249300e5da8d65071a2a1a4a4ca6914b637625bec2d11759281677488b9188a29e46638b78984b2fa42944c5f94b217646684ab39566317a78bcf1718bd396672c8c5e98af315c62f4a9f953e317a6a7c0711a9d2b0629e8a1f1c19295e5898d9a9a0f2bbc68349b795c2263c70c4e8f8b0e3a3c3a788f69b6b2bfc5128d5a98bf189462f4b5b80be2d6a4b5c05f1be52e4e592811f1a2d3a0663d8924941b28347064b8187122eb2624cc4917022a647404d9b943e366a5c1c21917053c1e5268bb09cdf24f41108c5a95ef2bdc03982091cdd2bde6ad8af71bea163c7134ccb9dd222e46654e139dd204bc4c08e12937337a42e4811f1655306e155831d0bb6008c56d8cab158a347a4edc9db13ae3612521ca431372306a4acca2b12b12ace5b6895112ae2acc6f6827b152926f658d8c6f067238324acc76719a1290e5218b7a95672a7c55989589ae327dc4fa8d70984311ac2398bb296f72dec75d4cb38c2a2dec75d4a879dd222e45434ad595aa06e46594b9d871e3342774cee9173a30844de8c851e0e1a145158b1f17263c1c58f8c21137a32144b58db5001218bc4878bbb1afe2f9c4db8a57165a398456085331d7637d45028c24972738346108ebb1e0e2cb461089bd190a295c4b58db5172613d45dd8d7f1cc237cc5be8a0505a230925c9cf07184226f46428a5714561a144b586f11a89309602d8cd4936f30844de8c851e0e1a144b58d17165e3aea5becf07163e30844de8c850d0a25ac31f8b2d1a2d378e60980091c19324602f8c9092c71c1c24d8a829e0f11b46108c5f18ae30844de8c851dd23c1c1b78be517d214a46148b2914ae258c6f18b65038e2df45f189b716662e746128a2b17262c6c5d88e0d0de20ce46a28ba318dd26de6108eba9bc73ba45ce8c2117ee36d46f189b713f225244b189bd190a3c1c1b78be5180635545f18c1916c635bc0954c03984226f46428b9314562fdc6da8de3136e27e452b8c031a8a18446eb8c2117ee26f46428b931456295c6018d450c2215c46688db51816378c4db89f916662c044b18b291e0e0dbc5f28e07064a00cc7148cd518e62f8c67a811518ed375e5998b01165228147138a031bad381e6de83d91c0d300e61089bd190a2e4c5fb8db51bc626dc4fc8b331292258c52b8f0706de2f9427a8e31180631cc0368be318ee306427b8ba91556198c6bb4c0398422fdc6da8de3136e27e459989bd190a2e4c52b84f51c6235fc1568c0b138233526f1cc2112c63c1c1b78be51bc6300c6a88be31bce2fbc6398eba9bcf379c6108bf71b6a2bbc7198c21137a32144a489631e0e0dbc5f28aed18062f8c6aa8b4512522fa42948c2914c637bc6a68b551bc62e4c6f38d971b32295c6da8b330a0a0aac1a788330f6a10d4636837b0ff234746f2802d18ea2d646128cd316362d346334e3393f224447194aed98422fdc6da8de715da27e46f18d991292258c783836f17ca2fc45e88b1d155630646a88bef18e62f8a5e8cde71b3236d46108bf717e22bb44fc8b33137a32146f18b9314ae2524783836f1ade2f44633885f17de354460c8ba51c7a2e945d48bd318d12f464a48de31bce258c783836f17ca2f8c60c8ba517a131ce5998b01184226f46428b931456295c5948d5518e6217c6fb8df31bea337c71384f500da33446a283dd0c2237f46ad4aab974a2ea471ecbd31c79319e5158df71be6002427a8c669adf30844de8c8512c63c1c1b78be51aaa2f8c60c8ba517a32f4c6248e3d18d2362a6f1cee9173938f641989291b6a2d1471e8d7700f20dec6f18bd10e0635bc5558d9f0e9e3a3a6f3c9491dd23c1c1b78be517d204ac3318d771bce386c6b28c5917522c5c5908bc915ae2a5a6f3c9490cc635dc095896318ea379a70dcf0706de2f945f485291852386c58d8b1d15ae2a326f3cc21137a3214783836f17ca2df45f18de71726371a6f3cde712ba2e2a6e3cee91739257661089bd190a355452b8f0706de2f945f48529185225745f68c6892bb28ac6418c13178a0024156895d1c1935de4198da89bcf3ba45ce49bd929211cc4a48369137a21b44c38cfb1b6936865998bb0937b38f44de8473067a36824dec9871b6a15444de8e3d0b8a36845a28929113e367c1b489b51512161c6f388811aee) (ReplayFast.packedGroup 6 0xf0c6364f07949e3c1a629cbe90a5230a45318dee946725445198c5306de29ac71182071c9e260c4eb4c539a9a37bc5318c290a522f945f449d79c2e03c458e4a339a9a28cc4eb895f18a635346f78a63185214a465f8d4f09ee363a519ce9f14c637ba4ebcd4d13ae3a7c6148529146630a429489a117d22f945bd836e946728cc4af8c531a9a291c5bd8def14ba2dc4660857f13d627d44fb8c7519362ccc5258d5293d7290c58f8b2f196637dc5604a3386de2f945f449d794c637ba612cc2514c5292e6cb8ddf149527664ec89d71465279e4f38d5298e728bc6394bd397a63122612cc2518513a3e06e8e8e9a5324346984aab9326182c5554b1796ae2d842998b1695132c744da855115113ade57d8b330b163adc69482650fa205544f54d7b99aa3982747c079163a20cc7474f13930e23647894c4d930a2eba4aece2312ba348a50dcb0114ba286a771cae515c23b8a627cb7b13422dc2655cd67195b2f141568cac945736847208e0c96e32dc45bd8a55148e3a0458d892902a228ac5178e411b423832740cb7102a231247408c9b17da38ec711899f16f6291c5898aa919562dc40a8899f16f6291c5898c491d022fb46148529163e313a655ca430b2e0d5c6844b13945628bc5898da11b35342656d83c3004634245628cab1639313e5b88b7b14aa2c04523815116a228bc6dc8b2f189e31345e58d7b1d8237cc7188b7d0ffe2caa627cb7b165e29545808151145628bc65f8af709ea2eec5c089db1d822b044f28e9c97971d6c2528d171a321be45304b7d96fa37ca5c5c2190ae225b25ceca55055a2e746f84e8189c62fe262dcc5b13ee27d47404b7196e22e2c6914c5b925627c44f78e809cdb26845bd4e5589d2339a5b8cd2308d62dc42358e55168230225b8cb711cab2d0472a88711cd92dc64c3846b11822dc462d897911b22f2a5c5ce2312bb230458e85051841371e2358f1719f1325e4da8c9716392ec65978bb0951b20cc6364c6195622b9c1cb8c6098cf29546334e2d92f238b2719c5291852298a6dcc47916f52bde342847914b2288c6a28479165e2c0452c8a230c222ca43428af719a1255e4ab8a6b1c9e36e24dcc005038a2cbc23c8a55137237c26a8c11f1bd22dea726c8d91e252aae49c880f19ed2ade46c85e71765331659b8cc49a970d5c2cb89ab135e3412683c76716f524a61788b7a942f1ba450b4d97802e2dea502ca6714d12ae61168a3e95ab1d8458e4b7f98b230c46b28cbf19822ed402f83c317422ff2735ce9f1d422aa25eece6b17b92ea65d48b7e9aef35dc56a4ee995723ba25b1cb631dd129a65348a049e27365c7894e8f92523a3a6cccd991a0d349e6938d4a97b735dc5ed4e6f9a4e39ba6a7cd4f1dd13be66938ef89843365c6104c1b98363ba273dcd971cf53a866bb8ea099532ea46544d2394d2348a5a2cb45156d36a66cc8da897f32ea45fc4cc79aee331a4adc92912b536e66bb8db8941f283c7744cfb9b2e33ea5ebcbd71dd139966bb8e649a372aac68d4c419b3231026fccee909362b640fb85db1bf22b0c68d4deb94d237aa733cd971ccd28c65188ee893172ea44c54de798ee379c7264c099a4e302256bcba915ad2fee6938d9717f533be6bb8cee985b2ea46164f0d98ee3c325c3cd77170d30e66938c38975f349c5d74ce59a4e339266eccdd1dd13c3e6938f0e953b2a747744be197522f82756caab1d59316e6938c5a9c9f29a47274a35975228d262acc551dd12f7e5ef8ee89e133c247744a899b2e2a22777cd271ddd3c2e6bb8f0a9dcb35dc7724a179a4e285a775ceeb1dd13b4e7698ee89cdb24a4736494798ee251a65acd771969390e6cc8e429ac335847744e739ce63ba273ace751dd138b67168ee89ad335a47744bef97de3542725cb45132e266c5af811f1c952a8e5518bdc999b33345ee4d5f94d2357a6c4ca691b1137665348dd8949729a45254d759aea3ba263acba918e932ae5558caa985730ac6a84be397c62f72622ca69188939de6cb8e7698c331dc6304a7994d229e262ecc7718b931ae6938c6a97872ea45e14b739b322dca64acd9919292a166bb8a84992f365c64b4c8f9c66323a613cd97184d25c65d4897095072aac5414d3d98ee34f25cfcd77173d38666bb8e189c2f35dc70b4d379a4e34da698cc771a6134be6cc8d2e9c2335dc7084e479c66391a64ccaab193131b66cc8c6c9a3f366468f4d0f98ee343a686cc771a192a5e49484ce9a172d146854cd3968a334a684cd991a1134166f38d049a07379c6814cff9bce33fa67ccd9719f12f26494801c99ef349c67b4b179c660e4a679cde719e52ece6cb8bb299e3365c6784bcb9b2e2f2a676cd2719d9339e6938ce699032ea44c3802b1901386e6bb8c191cc9367e52d8b7a9bfb38fc59c49499b2e261c1b4876119e1368600489491b4139e66bb8ae113062d0470c499594d229546c44b5b89aa32f24b1caab0046258a4f5c9eb16b5271e6cb8cf9138e2f2a61acb45159a2b2c61a493f8c2a30da771cc591dc52e866cc8aef08020d5c6844ef39de63ba26a8cd5117b930665348e4f0df632124e2c02b19092c765348b1d17ed27fe6bb89fe9c1f35dc7078e1715c20bac72c4abd8b1a3ba45588939157a27125eecbdd18322e8255acd271dd22ad449f8d61157a265433e8d69130a33dc73c8d3699bf)))) (q (q (ReplayFast.packedGroup 6 0x32fc1348ab71722348c5b78e769933298c6fe4d1f8786347c5628c98956f2e4469185e716de25fc5bd8e67156e331465e8b5705763482771c9b50aa233e276dcb15002e28741118edb1c15342e3058ab69337265c4cd8aef0f6a342c5658d2e97231a14521815117223a7c5708b6f13062d0470c4b919722298c6fe4b9197a605445b78c4f174a1a145c88ee318b233045368a7116f61d9c52d8cbf0afe2ddc0968ddf09ea3a64357830716a53b8e5218ae113062d0470c4b9197a61a145218e2302a22dbc6278ba5163a367c5368b911dc6331c74f8d6518b2298c6608d99189e33044948aff1446290c6cf8b291c463a3c6c58c8316422bec3208c131aba276c4f48d809b332ff421a87b51b322a5c57386e51b16307465e4e8f9d1e353c6214d99886a1ed46cc89cb152d3b8e3428a431c462c740a88ee29e1719f43748c429dc731246638c751d3e2fb26d8cd4f1d212e466cf8685148605445b78b5709aa2e445218a67181636c25c8cb911d322f4c6248c4f174a2d944948d07198214a462c8ee318523c2c5f6847f131231b44e689fe97232f4c5218cbd1cf235926d8cbd303aa36c45c884f51afa0ab44148b57189e2e944ee8cc71d3e359462c8a6316b633042b88d4309c226ec4e08a3b198624aa6a1c1d517220ab46a18d41011a28444e0892a92d72cdc4b54c4f989e388c58e8e6d151a2dc47408e9f130603c45a08e169cdb313c5358a8d16e23a047278e9e989f2a345b88e811d3e38ec5d48c9a96e32dec4d08b71189e290c5468e6d1d3e0d5c2cb84031a0626bc6364c4f951a39b46278e9f128228a44788b2316a239b43428b9d1d5e29545978a41151a30a42948be917ca3ae44b28df3169a1ecc6a287df17ce346468b86f916be2fac09a83a919fd250669188c1136a1a644c886fb19f1259627a896517952e765978a41178a2e744ca4a8d951a2d7c4a08dbf14c637bc6a68bd5129e2d5473687431a052a366248941151a30b45f68b2314c637bc6a68dbf17aa39b44a78b551cde316c5108e3b125a2dec3a18c631a461a145de8b57192d25066248a8d185a2fb4591894114c637bc6a68dbf17aa39b44a78b551cde316c5108e3b125a2d445b288c11a461a145bd8a41165e265475787b31a8a13d43ef8d2b17ce323c68b4941981639b264bc8f116462cbc6d68b4d19e5251e6f78d4d17aa253c4a38b54991f2d7c6df8a631bde35345ea894f16aa2a34736811f187e251e6a78e9101ba251a6dfcdbf1a4639b46478e2311821a6464b4dbf951a1a146248a8d185a2fb47368f091b7e25045eb8b7b145224a44918a631bde35345a889951d5e38246c587b30e962f4462d8c4d188526563208c130c7e36244ca8b2f1be634ac6e7805b1a2d2f5e5208b7a92832dec6248a8d185a2fb451489291cda3c246df89411246298c6f78d4d165e1a145ce8bc51c12362c3a58bd718b631ac6214d8b9bde3b5c6c68d8b12963b245ff4a8d94860d5c5318e3b1c46165c58e82ab1519253e4a789551d2127ae3a18d039a0a0fa46814e6d9cda27aa708c98715c2039c708816719e125766778aa893d72f4c5d28b7116f62c044f58a1d12ba29541788a3514862ce458a82231d72190418d8b97188e2d1c5e989eb16f625741788b391d722f14156831b188e2e5c3208223162a28d45218a55143a2c045b88c9117422dec4f5895d05e22ce475c8bc519220c6c6238b970c82088c58a8a351486295450e8b0113062b842018b7317b62fbc5a48b6b13552e866b28be517fa10045d082ab16d6180472086f116f22dbc66d8b5712b6307a5d0ca4308020d5c5d08c6d15962dbc54f8d4514d609346aa8c44968f2a8c65f8be518b22d1c4c18a1d1692329c7204b4796d6100c4d54ca796de2f6a5b5cc1716d6029c6538b4717d62c0c27289db16b2355a59ccbd316e228d45d28b3917a62dc451a8a431b1e0d5c4f58b7b12ba0bc42cb8b7f16de390c5b98e6b18da2ed453182ab0a5230c458e8be91cca388c5fe8eb71cd12dfe51a8a6716fe33bc5348aa914d6298c6fe4b7f97a62dec5998b71146a290c6c789eb12ba0bc452a8b51174a35946188b7f176a37d41e18e2b1742162c5fe4b39997e14a462c8c2914c628146fe8a6a9caf0f0c5d04d8f97a62b8456d8c31176928d651a895c96e72bbc2008b7292bb2dc44ae8d8f1d3e395c5318b3893d731245b88c2d17da3a7c6c78c49185a2fb45b88e9f130628d45218ae108062d0470c4a3597a631245bd8a5516e22e946dc8685146a2dec3428db914aa2dc45118b2313d636e474f8c2919de14a45548cbf1d722e8c57b49eb94c627ac6e78a3f0f66351473084f4946b28d46248b2f16a213d43ef8df31b9a2f9c5a68c2d17da3a7c614898319de14a45548be9197e2c6402f8d171a322ff45af86f9178e34ec5b08e4b186a27d47114a3595ee32fc2948c5918522fb456e8a3493eb27fc669c0f11639373e730864093d727ac4788b2f148228745918dcf17a62d845978c4f16a22e943208c130c7e334c65f8c591b1e1a1452a8d171a56016c6f94dcf9d7228fc6fe87b312ba1a1452a8d450fbe373c5f38d171a321be45338a6099a72f141568641165e297457b8df312ba2d3402f899b17fa130466949eb97a623c46278be91aca2a8c2948cef176a3ae45e282ad15ee363e6918c19118223642358bb2949f) (q (ReplayFast.packedGroup 6 0x14a462c8c2914c634b46248bd31c22290c6198c2917da298c4bb8d2315aa3a845da8e651292172461f494992ee348c7088a431b2e2c8c75c8949182618fc5fb8c4515aa3acc74d8be49a5b37f4711494992922c7274dc9771a463a6c46c89a9165e34b4539828f16f22fac07880d71ae938464bb8d230bce38424e4cc2914c625dc6918dfd1512388a73dc9771a46179c73d8b1c99b30de466c4c3392ee2f846914ee39dc630cc5e28a1d13922c6c78d49c997a625dc6918ba5139231624decc33178a26f2726c9771a46179c4c385511c9925de6248c4f144625dc5218c751bd2333465f8d070a5230a45318bed145629541568bc51d7226e45834a5598922f4c6f48cbf174a25dc5218b7b18ea14a46148bed145631645318c4f199a341c52a8a2317223514668824d07ba29a45358403136e38fa6f4cc49189e25dc5218b7b18ea37a45158bed185214a46608d07193629545c88dfd14d631144ac82ad09ea27046628d7f1666335471849599892313c4bb8a4316f631d46f48a2b17da30a42948cc11a0e28bc52a8b0114462e446a28959049a15c43088b791bae2ccc703883315da37c2515ca2f16f629545208a2317220bc458d8a2a9bd32f4c624897714862dec63a8a2317222e946278de9177a25dc52184031cf12ef662c8e9f1982298c5f68d0714522c1e6418d8a9bd331244bb8a4318ea37a45e98b7b14aa25dc5118b91174a313c1788b070c82304c5e282ad1a8a33445de8b5716663b846f98b61140e2d347008e4707ba26746608a6b140a3162583cbd316f60bc44bb8a43167e29545118b91189e3ae458387b3137235145f48cc1055a13d44e089bb198a2ff45598a6b140a3a7c6188a63176a258c6218b411da52c1e5bd82f11d7229545118b91189e28fc5dc8b07161637d45e98a2316f60bc45dc8eb9162e25dc5218ba5189e39ac5318def198e353462c8c3119822ed42f689631ae23be47484df59bea26e45f48cc110be15145fe8cd11ce63ac26faca551602288c6f88df51bee1f7c6a28cd10c2236f47708a07017e37ea6f4cbed1d3e100c7324eb19d620ab24dccbd3174a14a462c8c29176a332c5318a87164b21ac6214e6b9d3e2b8475c8aa91cd623fc186834b1d5a2a0c561870d1a61331e71d8e23198e2c72676c4e919d925de5bd8bd312ee2c946dc8a2317222e946278a41165e29544dc8c331bd22e4452a8ad71b72288c31f84a5177633446a28bbd07b22be26f4cde91aa217245f18cc1199a34ac5fe852912ca30a46cd8c5912ae25d45318e9092ef2b5c6dc8a2317222dec52a89771c4e2dec594861114aa2c0456b8db914462e447018c491cc22dec52a8b2f18ce2b5c6dc8a2317222e5c5f38df51b5a217c6bd84f519a21a2c68b8ad11632384c4ae8bec9c071f7c7018d5a9c4f389c6a2497797a631246338b7b134236e45c88ba5189e33042948c59185225dc4b88bec9c070f746684d7b9afe35ea6adcdfb1ab5389e59784f5177635fc6628cd51c4d39865208b7a9b6336c461f4c6796f62c7c5178ad71b72288c5c88a4116022cbc52a8c671cc229045c88b129cc325947608e610ffe380a56bcb7b1b722e4452a8a2315ae35143088dd695af2704156497d855a30cc27a8b2f16022c9c58f8d9b14023b02709c4871c2525d61038ed292bb257474f4ee19666389a5decb7b14aa2c043088b291b0928a652a82f10c82304c6bf8b59198a2ccc66a8e269b5b36b45918b2f1452295475c8e0912ca055c6f94dad96462cbc5148a551a2e36b45de863f0a8a3b824bbcbd31646291c6278cc1132a14a475c8cef1769272658b8cf9936a154437d8cfb134e33e271fce3f13a12c5e5e98b7b130e348c52a8ee3162e272427a82ad12ee25d44be8ad705e22e946278eb9130626146b28c5918623a7c6608bb514c633846628d8b17fa27044dd892b0bda38245858b231be6290c5a6896304f62bbc5a28c42962f2f4c4bb8975130e348c5d28c4f162e249c4c1898518b23a7c6608a6307ba37bc6a68c5a962f2dec52a82f11dc62ccc6f88b171c512b5e52a82f118262f1415689c91666389c6f88b17969a2c5a771cb911a46261c5c88d2316de3b8a72dc53d133528ce5d28bd2924725345f48528929b254c6148a6292a7254c4a68e90924f249c4918eb0979f28cc5e7494f929e30a45314caf9cb632ba771cee3134e33ea4cdc99b17d214a46148a631bfa2f4c624899b17d214a46148c4f17c62e446918a430bce2dbc7118ad7166e290a56bcaa315ae2b124cdc99b1c462e446918a430bce2dbc5628979163a310416e82ab184e027423f8427192a35a46ba8cbd18922f945c88d231c462b1458e8c410c262fac3da8bfd16be31d45bd8b37189e330465f8ab71c462cdc65f8c4f19822e4469185e716de25e44bf8b1d16f629b462082dd18360aac6138c750afe027423f8427155232546b48d751db6220464d8c42956f15fc5f68d97156d32f644085291852298c6214ac59722348c5b78e7695af25fc58e8b7b14da306c63a857f176a3b6c5f64b379722348c5b789b51ced293e5338a6899332b94640499b94862dbc5c88d230bce266c5fe8be5189e261c64c8c290a5233045278c4f185214a46608b6f1722348c2f3899b17fa31d473b8b7b12fe2cdc42f8edb193637f2527caa9149e2b5c5af861317d637f464d8d971dc6) (ReplayFast.packedGroup 6 0x2f746f38b54952327e46318a7a937b2f945e98923195e279450f8b1f17062a8c5e78be90a5228342f689bd1c12001460980091c1a08f45a08b491b16353c6148bb51522298c56c8bff093631cc6868ac315623ab45aa4c73989e2d7c071893e93cb2f944918caf143e2c7c5c18aa315fe2f3c5f48529141a3b445ec8a2f13a2279450f8b1f17062bfc5068a2f137a00146398aff001218bc6098d67190637645968b2f09fe37947604c739c1a0ce47058c1301f631cc5878d170b9234524f2cbe3152a39bc5aa49579bb200226c5cbe517d214a44ab8d8a9adf2bfc58f8a1f0bda38246b789e518e53abe57f833908de2e4c7574bb180122ec46098d671bb124fe68b8b3117dd2a566278ee91e1231a45f78afb152925165f28c4f124632bc50f8b1f1706275c5f18bcf17d214a45068bd913a22bfc5a58a2f1486261457d8bef1dd22d542748945163e287c5178c131d5e359c19c8e0d176237624a2c0091c1a2d0419c846f1a6e3abc4a28b938c82297c6c24bb194ba2ec257dcb3115f62e4c76084a493af287c58f8a0d181a275c3dd8c131ace24fc6ec49d781f6345249fc93f13ad30363dd8aff163e28bc64185c9118e19046098c0d0ea6279c52f89da94872f945f485291b86255e6148a62998300ac6f54d0796622e4a596cb2d1a2d39fe5f28cfd16ca267c46089f916ee2f8a6e1cbe5189e2fa42948bd91b8639fa491cbe5124532be6578be597ca313e1b78c49189e341c66085291852255c5218d9718ea2fb2691c5551639341e6838d231b2e326464d8d071a4637f45724c9992ae32645214ae595ca255c5358a4f1d3e388c614852917d2290c2f3899b12ee2dec58e8555183631045548a570c5e2eb42c587b517f92b9662489571486365c5f68ae51901341e5bd89771a0e04b452c89571336288c4bb8d0716ee13d2511ca2319a1255e6248bd3189e255c5d28bcb18b233044bb8cb316f630dc27a8d971d3e2fb457b8be11a452f2e4bb8bcb1a46296472d8b1f1b72287c5178b7b14822c045978af712fa3b3c5dd8c3d13b62b0474e4bcb9892365c6278bcb198214a46148be117d92f2e5e58cb31cb6267c5238b7b13af2cbc7674bcb996625dc61b8b7a9d9f18bc58f8a571d9e2f2a4abc9571b2e326c56e89891785255e6fe8a6b1c9e388c4c189571886081c4eb4cb599962c9465a4bb987ee0e346214b818976310a78bc5551835365e6278d971e2e33045c08bb9183219025c0cbd317022a1474f8a631bde3534618894d129e313c78b8cc11b2e287462d8ab5189e3c5c6608d9712ee3ae45cb8640956b2ed455a8b07189e3c5c6608d971832190255acdef1a9a203c6fc8b5518722ad46214df9930a3be447f8df918852aae407860b155639545aa4c1992ee2e5e5bb8b7a950b313c78b8cc11b2e25dc4c1895719de2a145318aa91d72190418d8bc5172e311c156800f18322e447328d2316b23ad46f68cd31d6a2d647328b15044628744a88e7d1dae231c5c289971332182c22d8bc8970b2e144e84cd39c46334c76b8ba7118e27644e8845b1c2e03c458e49d9962a088c50e8b85970a27641ff8c171b012a164ab8c4f1e2e33044bb8a85178a0ab460c8dfd1c46334c6214a85989e3c5c6608d97143a2c1c7328dfd1c9e29aa5c8c9771722274a60ccb6f13a6306278bcbd317022e942948c591852255c5318f1714d6388c7278c4319a7260c1038cd31c2d3c5e2948c2914c637f26cbcbd317022e946278d971e2e3304521852918b22a14614895714c6310a5dccc7912ee28745c085ed1c122ee45058b0b1056292c5bd841514ba15fc6f889c11a71254e6f78d4d12a6316c49e8829142e36c2506ceb50c5e28326c1cb591b052e065c08b1b144a2bfc6ab8a2f0c82304c5608d9f165a33d46c14d5797023c5c58d8a251cb628bc4bb8a3f16f60ce452e8bb11c19360e4ed8c3d1b053c5e4788b7a97032e044d08b7a97032dec58d8a25145e313c5c08b6505e2365c6918cc10a523c1c78b4bad96662eb278bcbd31486396c52b8e0d176a2d2456d80231e2e347a5c0c97716f6297458d8a251cb628bc57f8b8116f6291c58d8a25145e36825c0ce0d0672057c51f8b330c822e5c61e89db1702355a4bbcc4f12ee348c65f8cc1199a14a44da8c2914c639ec6248bd31a5a30cc6278cbf198214a46148bed16362bfc5318be317ca333472d8a1f145e3b8c4d08b7a9dc7291c5bd8b2f11e22e0c7718bb500a6001468b8d1916be1be45308beb1d9e00243178c131d8238245ac8eb51576101c73f8ad91a5139ee5218e7b1bfa388a65fccbf13422dea65fcd2d1cb6287c65f89bd000a014c4e48a43163e32cc5c18aff145e291c5bd8b2f1a2e34642e485f709fe298476780090c5e243c5798afd1d8132fe6248c3312ee348c5f68c290a5232fc71d8a891c4538ee6198c9b1c7527266248c3312ee348c2f389c91b2e34b458d8e5b143e28bc7548bd31a5a2c6c4bb8d230bce396c50f8a2f18262e5c0048e4d1c1a32fc0af846f0a52367c5db8db514063a9458e855518353aa67548e0b16f60ce46d08e0c93932fb46148529197e15447894d2d97a625dc6918d2d136a32fc5d28c59130e27244bb8d231a5a26d465f85291852298c6fe49c99c462b5458e80f11682385a696cbd3174a313c69689771a46261c4e48cf9186134b66668aa3197e))) (q (ReplayFast.packedGroup 6 0x362c63c86411d6a27ca72fc9831ab23962592cccb16492b565f48da11466316462485291dce2b5453c8c2914c6397c74a8c851772349a72fcbe90a522b546148a791b42312472f8bcf17d214a46148a6318ae29e46d08a3318b23b9c4c78aa3143a2f4c75c8641178a3ad415689fd1a4e321452c8d45049a398c7074d27931e39646acc0f10ec2385a56acad518913b9e5e78be90a5227445ec8d591dcd2b566d08ad5179e2fa45198c590a5230a45318c5b1052349a56ac99f179e2fa46d08a3318b214a46148a6318b62f4c5978b650f7623c40d88be313f229ec46c8ad505c62eca72fcbcf17d228cc62c8a6318b62f4c72f8be31d7219045e28eb5055a27f47878c2b1de624f44da816517bd3bce6428571009e351a693c93d1306349c6218ef3071a33b46574c6397c6318c6428a411646302c4ca8eb912b9397e62d82211cde24f46938caf1de6310a514ca2919f2321268ec2e31ca92cbe50e8aa316462bfc75c8641182618fc5978d890e1e3472597ceb5165e29745948d8297a72fa45198c590a52316c5da8bd31aee310a672cc8517c626d434c8991138e396249cc93919c936866d08e5f12a230947644da19b422f946608bf897cb2f9453c8cfd13423aea67ecbe90a522f9453c8cfd1b4227e44d18ae3138a2c4c6544ae397f236825f2c53d17ca368411e8d8b15c626045e14b1f80e2310a5f2cda117f22f946d08be90a522c7c50f8a0d17b227445fc8b651316362c2e48ca914ae243c5f38b2c97cb138c5f149479e1221c44a34c5397ca314a612cbe5184a3a0a62dc92318b52f4e5e98be5180526365f2898c995332a45e94cb997ca32e26b2cbe51aca2f4a6d7cdaf17a52fbe6278bee95472f945514c7b924631ea5f4cbe517d1397e5f28e5e9857313c6154be397ca2f8a657ccaf12462d525dacbb517a52ede5db8bd298d331a45d78c4298932f946248be90a5230a45f64da198922f945e78be90a52287c6d08dd518922f946d08bcf17d214a45408b6f1bd630a45318bed1bde2f645f28b65143e269c4608be31ade32bc4918be513262aac67d8d8b181a2a8a6b7c9d11ade2792540cbe5163e287c5f48529141a2a044cf8d669bab30a45318bed163637545b78deb1bde2f645f28b65134e23045f189bd195e248c5f288c117c6269c5f485291852298c5b2899319f62aac5518b071cfe19024dec9d10bda38243208e7f13c9375653c8dd513423aea6eacb651ba92796551898719f5359e5f28be90a522d946b389e5137a2f8c5ee8b1f143e28bc7678bb113f2383453d8a591c812f765518c2914c608f46c5887117b927965f28923195e2f4c6b38b65143e2c7c5c18aff179e2fa42948a0d1da22f6451789d113ca25144eb8be304422a545aa8ecf13f229ec5da8cab1bb200244d689a91c1a2d045a48ce7125e2a0a767caff163e287c5068a2f165e29746c18ece9acf2f945b28d67137a23045f14d6797ca2d944f289d711822f8a5eecbdd128d3b3e3208d671d9d26f66b789bc9b4331245f28be90a5236846148bed0a7a29e46c689a11d7536366278be519fa2f3c5f485291852298c6f58b6f143e27e46f78bd91b1a27447338c2b011a25bc00b8be308d623645d9496f97ca37ac5f4852917b236344e8896f0aa23c4a4b7cc4f17ca2dbc7338c2b154625bc46c8bb308d62f8c53685ed1bbe068c66c4da198922f945f485291b422f944918caf143e2f3c5f48529163e28345408de712621eec41c8be3126a38345a08d171a7a08f46c5887118fa2ac43198d0f1ac22b347164931989e2f944918caf17a6379c4d08aff179e2fa42948a1f163e28bc5c1893117ca287c58f8b831bce28bc7748c4f1bce268450f8b1f141a2d2c6068b3117de283c5218b1f143e2e642f683ff1bc63822774cbe31dd227845d88eaf1c193ba65f28c4f124632bc57f8bcf17d214a458f8a0d1da22f6451789d11dd2283c518818704422a545f78acd159e2d5457d8cf31b153ba65f28c4f124632bc5e78be90a522c7c5068bd913a22bfc5a58a2f1486261457d8bef0f0a3ba473a8b5512f213a45a08d3692632a8c5078bef15f62cc46c58be317ba28c45aa8acf126238345a08f0c9b4329e46148bed1b42268475d4da197ca29e46d08e95190a287c58d8c5719fa28bc4fc80171e0e2f8c7558b7905ba30826c6cdeb16de23643058bb29bdf32bc4918def1d9213dc08a8d8d1556316a6d0c99f1bab33f44fc8a1f1636283457f8a2f1baa268c67e89f9143e2c6c5178da09bab38345998a5b1b06190419c8a3e98fb2d5463bc30d18ee31f268bcbe517a62fa42948bb69a7b2f944918caf179e2fa42948bd913a226143ac8cf71caa2d5267bc93919ed24d64d08956926324c40044f0d9e1a2eda679ccf3126a2d0469e4b31966213fc68b863f1263304c6b38dd89bcf2f946f38be5126237543dd88f103622f8c4fc8a7b11b238f26eac9e1143e2c7c5178bb11d5e3832498cbe513ae2f8c49888f1036227e453d88d91c7924c65f28923195e313c4eb8be3179e2fa42948a1f163e28345ec89d115fe3b445178b83128a088454a8b5512622f946278be304422bfc6098dd51c122bd457d8bef109e1d0c67949318c7e2d0467389311a0a33cc5af884f127d379e5518de70f7623c40d88a9117c5379e5f28923195e2a8c5e789e5137a2f8c11e8b411b16) (q (ReplayFast.packedGroup 6 0x31ba773c9d31a163b9a5b1c15114f52f3e5f18bcf16de2d8c7738c55047a362a5e7c15114f53ad65f485291852298c58d8a2515fe3ad43208bcf171e2f8c4a3823d1b152f3e5e78be90a5230a45318ee71e122fa42948c2914c6005c5178b1b144a2bfc4a984f71906296c3204f099cde2f8a5c7c017171d3ad65178eb514b526d65b789b51b41360e5e78be90a5230a45318d8317c639bc773823d1b1636841ab8bcf1e120e5c4f58cae9cdf39bc4c28c69195d360e58d8a251b0636242f68c130bda289458d8a0d145e2bfc00b8e0914b61902609c9f914f613241ee8e0918262f1400482ad1c1a1bc46a34d899b063b9c6c48017130a2f3c5f485291852298c6058d731e362ed47178c391bf232ba6c4c9f914f6132478d8cad1b1137e66fc8ef91701360e5f485291b0627e46d08d73163a2ed26c1c017144a2c6c5068a2f15fe3c6c52dca5b1666360a717cd731c5e35fc5178b1b1b1629fc66a8a5b166638c262acda116823152685cb6f1a163682785c9d316de2f3c5f485291852298c5198c591b423c2c5e78be90a5230a45318dfd154628cc62c8b831dce26145838b3f1872370c4b08cae960f005c5518be90a5230a45318a25160e2ddc3204f0b97c63c2c5b78da1111e2d8c773823d1b162b9c1cb8d2f159e2d0462e4f0b9e1636846308b6f1a963682630cee7047a362c6308b1f17513c2e6578f0b1dce08f46c58151190a31141ab8da914ce2de2785c7591e1639525b1cb631b4125864b08ef9188530e661c8cdd157a310a5c1caa3002e2c6c51285ed1c122ddc32049d3979e2fa45198c5913a62f8c5c189f9130e29ec5588caf195a295c4ab8c7694af2f3c5f48a3318b2274c5f18b8313f2261c53d8cad156232bc77384e913f22c6c5128da117d214a41ab834f12ae295c7068b41176a2d246738adb1a1132b658d8a25045a32b44158ab895632fa45198c5913a62f8c5588aa317d228cc62c89d317c62e0c4fc898714f629645128b1b0a5236847738985127230ac16f8571171625b45da8b491c822b6c5b28b4119ee008c684cd0902da347a4c3cbe3170627e45518a2f1636289457f8da1130e190460980091c1a11bc52f8d8513c22fec7734987970627e46d0888f130e2f3c5f48529144a2c6c5068bd916da2c146d08b8313f22fa42948a25163628345ec89d1111e0b8c69149d195622742582ccaf17f6274463b8b0512fe371a63bcbe90a52295c11e8b41176a31dc6c54b0597d214a46148a63145e2c6c5128aff1b4218bc18789571b0620ac5828a931b5e362c56d88ff072e0c346988ac3155e346c6214bfb911e0b8c6914ab19b4208f45a08d8b17532ac45d44d239a462fea5c1ca25163628bc6d08be90a522e0c5da8adb14ba368456d8bcf17d214a45128b1b141a2f645a08d1d1682368460489d1047a362c5588d0e9a3b32bc68e89d1047a31dc6c54a5d94ba2d941788f07190a3aac7068c4500462d245bc88331a3d297656d8aa314ba3c6c4b58e5717dd3c6e58d8a250c8218bc78d4b83945e2c6c5128a571e0e2e0a4e9cbe9146631645128b1b141a14a46148a631bfa2a8c4e98aa31636289400b8e5d15462ddc3204e5d9c12320c2f68dc293a727e46b98bb513a627e458e8da093a729ec52c89d309920ab47208e5c9ae7295c1118d7300112c762f38f17163926d64da8e769a971d646a54b63911e2d8a5d4cae71a1f0e5c6874da19b422ea456a4da19b42359256acda115aa3a845f48a3318b22dbc5f485291852298c4c18b411c323b945658eeb18853a865f48da1146631646248ad516de14a44c18ea1162a2fa45198c59164632d45b7898317d214a46148a6317723b9470b8c43106224ec69b4cb5996a3b9a58acc2914c62ed458a8cb51dce2ee470b80f11cb132d655189e116de3a844c18a1d15fe2fa42948c29176a298c1118cb51b162a4c5a08e1716922ca45378a8e95ab36845f48a331892316456a8d2714f22fa46d08a3318b22f4c6a78b650f7623c40d88be319be31144c889b50d32271c5f84d4f97d214a45e98c2914c636845198c591a9e362c63c8c130c7e341c5f78b4117d214a46148a631b4228cc62c8ed31886393c7724a7994f2315c5b28e951962339262bcbe90a5230a45318c5714f231245138cf9190a2cbc320831b188e28f44c18d4f1b162c845a08cef1c1e2ed45a480f10446305c5bc8d81049a2a2a597cc4918f2353c6c54d2797d236845198c591892349c53c8b2f11e206c45a08d5919bd2cbe5f48529165e2ed45a08a869a4f2b545f48da1146631646248d2717d228cc62c85291cbe30a45314e5f9892397c4788eba9cbf312472f8b251b1631e43208eb513e5397e6248be90a522a1c5978bb49a4f349c74a8c851682397a693cbe90a5230a45318aa3144e36845198c591a4e2a1c72f8bb5190a3ae45d18c5e99f3264467c4bd397a623c475d4bd397d236845198c5917a6298c6bd8c630c82268c6c44bd397d236845198c5917a62c946c58c790c823ad44f94bd397a62fa42948a87176a2da475c8c130c7e386c6c58d0717de3b4c62187c1173d2f4e5e98c8498c7302c4c18a2918c535ee5918a271c123aec2f68c6297a72fa42948da1146631645438bb518162f4c75c8c130c7e19046838d7a97a7362c6a7cccb1a9e310a66fca7b19bd356662289831ab2299c5bc4d27964a) (ReplayFast.packedGroup 4 0x2b746248bc31892262454c4add98922b7454c4c4998922a644c18d8b1996257c7194983855e260a624cc4913e2257c54c8be90a5227bc4928c53131a30a476b8a6315be2e1a4f7c9f113de257c54c898317d214a45908a1d16b219044928c53185235345318e371886263c5dc8d77176a088c7058be30eb23bba719cbe91c66310a4c6c9ef131a31ec2948ed11a992a664c18a990b86260c54c80ad13e2257c4f7892514662fa42948ed11a9a3b5c4c58e369533260c65c8a9894672fa45198c4918b227bc4f88b2713062c6c5128b590c8237446a989c115e62fa42948ed11a9a268c72489e315462bfc6378a3f17c630a46af8a63149a39bc6da89df18b52bfe4f78983164e2c6c57f8223178228045018d5d1b6a294c6af4e4993062d6432088950aa631bc72480ad0b862bd24f1c983164e278c5128a1b1abd257e4af898293df27bc4c14b27964e260a4f8c9f11307260c63a8da09307260c4cf4b87970e310c5dc893b1539260e6d08403130636845708b411c31267e4cf8be91466312462c89d31d6a27e46c189b502a229ea4e9cbe9146631644e98f0b13f22f3c78589f913a62fa45198c5916c63c2c4fc89d316de2a8c5f48a3318b23b9c4f08a2f1636289457f8da117d214a458e8e77176a2edc4bf8223151e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000040100000000040080060000004000040482000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000040100000000040080060000004000040482000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b126 : plus l z d 126 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 126 = true ↔ _s 61 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 61 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j16.mpr trivial)
  exact peel_all [8,34,47,58,66,97,103,106,114,134,161,162,175,186,224,234,253] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b48,b51,b53,b57,b67,b80,b81,b87,b93,b112,b117,b126]) rfl
