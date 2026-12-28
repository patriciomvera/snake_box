import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 101717107974297)) (leaf 138005018599603)) (.fork (leaf 4374801) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 4424189) (leaf 4325653)) (leaf 55056939)) (.fork (leaf 1158785629363652716749034520660) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 438945358537)) (leaf 106114751766673)) (.fork (leaf 1049843277800734667185862017064) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 4571523) (leaf 34637770743847)) (leaf 4301323)) (.fork (leaf 665) (leaf 4571565))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 134702859460661)) (leaf 4522397)) (.fork (leaf 444985893593) (leaf 4506023))) (.fork (.fork (.fork (leaf 55450203) (leaf 123710025113807)) (leaf 4440493)) (.fork (leaf 583) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 469148033815)) (leaf 469282267927)) (.fork (leaf 4211071) (leaf 1104319288916514748262167855166))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 871577492225609516479219892256)) (leaf 15976151900248694787)) (.fork (leaf 58384647) (leaf 135805324288227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 55531042054213)) (leaf 48934106603603)) (.fork (leaf 42334217707533) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 5021876)) (leaf 18144022437905)) (.fork (leaf 53331750035473) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 123709085556937)) (leaf 130304007577645)) (.fork (leaf 112707257344069) (leaf 451160662759))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 132507057823917)) (leaf 39033669476355)) (.fork (leaf 4243763) (leaf 4407683))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 443375084243)) (leaf 846815667870933741150711365654)) (.fork (leaf 57662313) (leaf 4276553))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4506057)) (leaf 67626341195803)) (.fork (leaf 140204713140347) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 70927023808609)) (leaf 55958169)) (.fork (leaf 136904298930329) (leaf 41743278143))) (.fork (.fork (.fork (leaf 55614063) (leaf 140204577906811)) (leaf 990414902064898750246649135120)) (.fork (leaf 139100905971885) (leaf 673482904471784551806394269704))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 762606125262424593148619816980)) (leaf 4587977)) (.fork (leaf 58384665) (leaf 475322802985))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 72018481422339)) (leaf 4596271)) (.fork (leaf 713101823203226734181224742928) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 123709622460617)) (leaf 46843117578)) (.fork (leaf 99516339658901) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 66528305913909)) (leaf 24740957888517)) (.fork (leaf 135801968320663) (leaf 42951385169))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 57072417)) (leaf 45501833335)) (.fork (leaf 457201197817) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 53762445)) (leaf 31339772813337)) (.fork (leaf 46734143692805) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 688339999733990169691568619526) (leaf 140200686117047)) (leaf 114912858317001)) (.fork (leaf 122609976598687) (leaf 4243757))) (.fork (.fork (.fork (leaf 131406606491791) (leaf 138003542139035)) (leaf 4522419)) (.fork (leaf 139103053652125) (leaf 67627683438643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 841863304062557166928214507588)) (leaf 98416693764227)) (.fork (leaf 4210971) (leaf 4473289))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 68726792429613)) (leaf 132506789159081)) (.fork (leaf 85214097530891) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 42334217674757)) (leaf 454248047345)) (.fork (leaf 45636067449) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 4538769) (leaf 732911281978543932467369508872)) (leaf 673482905652448238364382052360)) (.fork (leaf 4309265) (leaf 4309289))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 53286355050)) (leaf 1084509830362490931464203714614)) (.fork (leaf 64328477483107) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 125909316690019)) (leaf 125909315919971)) (.fork (leaf 121506572230797) (leaf 1208304440340565946931072008296)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 30239724216359)) (leaf 4596271)) (.fork (leaf 114908697059465) (leaf 4587991))) (.fork (.fork (leaf 4325683) (leaf 117110136316053)) (.fork (leaf 136905372803303) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 441898509007)) (leaf 99509627953173)) (.fork (leaf 54663675) (leaf 460288582399))) (.fork (.fork (.fork (leaf 455724622579) (leaf 55040553)) (leaf 250)) (.fork (leaf 118208171548823) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4374835)) (leaf 4325661)) (.fork (leaf 95115071037453) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 633)) (leaf 4407803)) (.fork (leaf 1059748007188411278803332268172) (leaf 66527500738633))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 139103322218709)) (leaf 123710025179351)) (.fork (leaf 4391295) (leaf 42414448713))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 693292363247137775041065943048)) (leaf 135805190037671)) (.fork (leaf 56908557) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 53332287299657)) (leaf 461765157637)) (.fork (leaf 1005271995260933923337441165334) (leaf 732911281978507899821858521096))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 473711993635)) (leaf 85221614641283)) (.fork (leaf 4210967) (leaf 4440541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4473337)) (leaf 140204578857083)) (.fork (leaf 53330676293661) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 4227393) (leaf 112707257475149)) (leaf 53332287332425)) (.fork (leaf 58399683) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4358445)) (leaf 121510330736837)) (.fork (leaf 66526426865689) (leaf 58384765))) (.fork (.fork (.fork (leaf 4391269) (leaf 140200551833759)) (leaf 4243739)) (.fork (leaf 4391241) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4489645)) (leaf 69827243532351)) (.fork (leaf 34636696870935) (leaf 133))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 29139004465157)) (leaf 139104127393965)) (.fork (leaf 4506001) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 457335431929)) (leaf 53942691)) (.fork (leaf 120406926319643) (leaf 87421577519247))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 172)) (.fork (leaf 53331750395977) (leaf 123709085573325))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 466060649233)) (leaf 54876693)) (.fork (leaf 4276503) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 4506097) (leaf 48934106112023)) (leaf 103915996749877)) (.fork (leaf 4227417) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 1104300550529394713165380698174)) (leaf 4276521)) (.fork (leaf 139103322218653) (leaf 4456897))) (.fork (.fork (.fork (leaf 58384741) (leaf 119311441666201)) (leaf 35736342700049)) (.fork (leaf 437603017411) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 136904835670185)) (leaf 53331750412361)) (.fork (leaf 53795217) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 57629541)) (leaf 4260129)) (.fork (leaf 4424105) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 53331750395921)) (leaf 4399639)) (.fork (leaf 4588017) (leaf 55417431))) (.fork (.fork (.fork (leaf 4440533) (leaf 49259331630)) (leaf 52228882915351)) (.fork (leaf 66526426767385) (leaf 70926620958809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 87, 79, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 124807791796355)) (leaf 139103322218701)) (.fork (leaf 461496689413) (leaf 47245819920))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4366867)) (leaf 671)) (.fork (leaf 655) (leaf 133606166782051)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 53328528744465)) (leaf 53330676293649)) (.fork (leaf 58022805) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 1262776220732490710621275799678)) (leaf 4506063)) (.fork (leaf 4424161) (leaf 72019286777859))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 1084509830141125496230477217846)) (leaf 114912455172233)) (.fork (leaf 4292907) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 137997098901595)) (leaf 4571535)) (.fork (leaf 85214231748619) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 34636696870927)) (leaf 30238650343447)) (.fork (leaf 137997098901619) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 5021748)) (.fork (leaf 53778831) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 43891023967)) (leaf 4407731)) (.fork (leaf 792339658304644129070137147440) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 46734412161093)) (leaf 4456953)) (.fork (leaf 4424133) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 97318390276241)) (leaf 136904298930377)) (.fork (leaf 44) (leaf 44025258081))) (.fork (.fork (.fork (leaf 4440523) (leaf 70927023824991)) (leaf 72018749874179)) (.fork (leaf 4391247) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 40266702889)) (leaf 4309253)) (.fork (leaf 44535388905489) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 4268551)) (leaf 4473301)) (.fork (leaf 4210975) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 136903762043093)) (leaf 123709622509769)) (.fork (leaf 66527500738601) (leaf 4456929))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 33538661785629)) (leaf 55827081)) (.fork (leaf 103915460059181) (leaf 100617327796375))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 990405230067978467210733617168)) (leaf 58384717)) (.fork (leaf 623) (leaf 4424141))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 53025075)) (leaf 4456943)) (.fork (leaf 132505178595533) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 72019286745091)) (leaf 1158785629363639204299945443412)) (.fork (leaf 57105189) (leaf 4522489))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 56515293)) (leaf 119311441764553)) (.fork (leaf 80823433846787) (leaf 4424137))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 57990033)) (leaf 61026049810447)) (.fork (leaf 575) (leaf 56498907))) (.fork (.fork (.fork (leaf 57728185999399) (leaf 120406926254107)) (leaf 4227357)) (.fork (leaf 4555201) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 15971647750865510403)) (leaf 653)) (.fork (leaf 4374813) (leaf 53328528777233))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 4555257)) (leaf 1247920940039705221737177612408)) (.fork (leaf 54303183) (leaf 1188499817268455151218130681952))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 708149458509379421723259224078)) (leaf 464718308107)) (.fork (leaf 4292909) (leaf 4235779))) (.fork (.fork (.fork (leaf 53598585) (leaf 97318389293101)) (leaf 4571537)) (.fork (leaf 68727597867061) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 87421577420827)) (leaf 4588001)) (.fork (leaf 1079557465668652625655670014100) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4374827) (leaf 4276569)) (leaf 1178595087991454503742496538716)) (.fork (leaf 35737953558581) (leaf 119310501748873))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 66526963769429)) (leaf 443509318355)) (.fork (leaf 1183538385630951721292142985310) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 69827109511223)) (leaf 970605442699177659059233914888)) (.fork (leaf 935920755438411884356153589818) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 985462537371051437238592258062)) (leaf 127005875314855)) (.fork (leaf 439213826761) (leaf 1119166712108022117865006071876))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 56924943)) (leaf 38655893521)) (.fork (leaf 35736342732817) (leaf 1025081454921766890906921844766))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 4358523)) (leaf 134702322458677)) (.fork (leaf 4473321) (leaf 56711925))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 1010224360840251973481320742936)) (leaf 136901614280857)) (.fork (leaf 132506789388457) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 767577834835439091427274276902)) (leaf 4210999)) (.fork (leaf 1143928535577249675705230868558) (leaf 4276531))) (.fork (.fork (.fork (leaf 40132468775) (leaf 7129)) (leaf 4211007)) (.fork (leaf 80814775779332) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 55630449)) (leaf 35737953542169)) (.fork (leaf 127008828317795) (leaf 4522487))) (.fork (.fork (.fork (leaf 43756789853) (leaf 737863646672391243276268879882)) (leaf 792339655980340863884071403552)) (.fork (leaf 4432411) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 577)) (leaf 4571547)) (.fork (leaf 4358441) (leaf 120406925860891))) (.fork (.fork (leaf 107211712913411) (leaf 14844413698051)) (.fork (leaf 645) (leaf 140204578824415))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 57809787)) (leaf 4497955)) (.fork (leaf 4276601) (leaf 681))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1247920940039705221737177874552)) (leaf 841863303177095435342177665044)) (.fork (leaf 110511187435657) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 107212249784323)) (leaf 120407194820635)) (.fork (leaf 117111747322053) (leaf 57826173))) (.fork (.fork (.fork (leaf 48453926946) (leaf 437468783299)) (leaf 4268551)) (.fork (leaf 4424149) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 35736342749209)) (leaf 57730333810761)) (.fork (leaf 132506789404841) (leaf 53401953))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 66524279119897)) (leaf 455590388467)) (.fork (leaf 4424129) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 461630923525)) (leaf 1188499817268446144018875940960)) (.fork (leaf 641) (leaf 4260217))) (.fork (.fork (.fork (leaf 44964896879) (leaf 4243805)) (leaf 827006209390692394298373619726)) (.fork (leaf 4522421) (leaf 53385567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 26)) (leaf 124808194449539)) (.fork (leaf 21441483431939) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 54696447) (leaf 4473303)) (leaf 70926889394241)) (.fork (leaf 747768376060085868192602570766) (leaf 112705109844037)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 43435608825863)) (leaf 47833655336967)) (.fork (leaf 4407767) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 4407695)) (leaf 4506089)) (.fork (leaf 86322065793051) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 4522453)) (leaf 127008023060679)) (.fork (leaf 464852542219) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 47380054034)) (leaf 463241732871)) (.fork (leaf 4276533) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 649)) (leaf 861672762837928402911926845468)) (.fork (leaf 29138736029701) (leaf 12645390409731))) (.fork (.fork (leaf 4424177) (leaf 742796666782183246296282071052)) (.fork (leaf 58186665) (leaf 53331750363153))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 1109252612881106658073752371264)) (leaf 132505178546321)) (.fork (leaf 47834058006599) (leaf 106115691389111))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 23641312026627)) (leaf 4358453)) (.fork (leaf 18143888236565) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 4538849)) (leaf 4407719)) (.fork (leaf 53330676293663) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 4571561) (leaf 1129071441495734758279226654792)) (leaf 122606218076311)) (.fork (leaf 68727329169461) (leaf 132504104607917))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 45099130993)) (leaf 58006419)) (.fork (leaf 4587981) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 4456857) (leaf 4465183)) (leaf 470758843163)) (.fork (leaf 130) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 53332287348821)) (leaf 85214231765019)) (.fork (leaf 53332555767837) (leaf 4555189))) (.fork (.fork (.fork (leaf 53017886822) (leaf 4407779)) (leaf 57731139264581)) (.fork (leaf 68726792233005) (leaf 4374811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4588003)) (leaf 35736342749201)) (.fork (leaf 124802288099427) (leaf 4374825))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 113810124972175)) (leaf 140204444672231)) (.fork (leaf 53959077) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 67627817787491)) (leaf 822024830477183337389646970892)) (.fork (leaf 53332690018391) (leaf 463107498759))) (.fork (.fork (.fork (leaf 57056031) (leaf 85218258296859)) (leaf 4342019)) (.fork (leaf 732911281978543928618877485064) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 140202833862863)) (leaf 4342049)) (.fork (leaf 4243795) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 4571559)) (leaf 732911280207620468745741565960)) (.fork (leaf 101716973658265) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 4522395)) (leaf 42336097181701)) (.fork (leaf 130303739076653) (leaf 5014111))) (.fork (.fork (leaf 120407060602907) (leaf 18143888220177)) (.fork (leaf 4506061) (leaf 84122774184073))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 70925010280481)) (leaf 57645927)) (.fork (leaf 7194383321030331514884) (leaf 4456919))) (.fork (.fork (.fork (leaf 4538837) (leaf 1109271653573455062323789299776)) (leaf 4391251)) (.fork (leaf 70927023825015) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4489713)) (leaf 53332555767885)) (.fork (leaf 58384725) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 1158785629363652716749034913876)) (leaf 58384669)) (.fork (leaf 35738356211759) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 53332690001999)) (leaf 57088803)) (.fork (leaf 70926621024345) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 58039191)) (leaf 34637770743823)) (.fork (leaf 101716972740661) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 62126769446957)) (leaf 39035280089091)) (.fork (leaf 693292364427837485998026178580) (leaf 792339658304644129070137147424))) (.fork (.fork (.fork (leaf 4456959) (leaf 657)) (leaf 136904835915977)) (.fork (leaf 72019286728707) (leaf 100615985504407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 133605898084451)) (leaf 1247920940039705215139034103928)) (.fork (leaf 4571573) (leaf 53746059))) (.fork (.fork (.fork (leaf 4292893) (leaf 121510330736797)) (leaf 112707257376845)) (.fork (leaf 1188499817268455153417153937504) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4325753)) (leaf 4522491)) (.fork (leaf 4571549) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 87421711769627)) (leaf 35737416605713)) (.fork (leaf 123709622493385) (leaf 4342045))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 140204444672215)) (leaf 4440573)) (.fork (leaf 4473267) (leaf 4571545))) (.fork (.fork (.fork (leaf 54352341) (leaf 140203907735783)) (leaf 136903762026697)) (.fork (leaf 4243835) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 4342041)) (leaf 101717107974313)) (.fork (leaf 4432411) (leaf 53188935))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 841863304062557166928214392852)) (leaf 55024167)) (.fork (leaf 5014110) (leaf 140200686117023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4473305)) (leaf 1015176725534081272640691126410)) (.fork (leaf 1252872095844639916863203786938) (leaf 4522493))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 138005018534011)) (leaf 4555235)) (.fork (leaf 121509793800269) (leaf 1183547452611514839356069363806)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 4211019)) (leaf 4260161)) (.fork (leaf 14844279480323) (leaf 4587993))) (.fork (.fork (.fork (leaf 450892194535) (leaf 1228113899115955198962762645616)) (leaf 41877512257)) (.fork (leaf 635) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4243717)) (leaf 69823350956063)) (.fork (leaf 647) (leaf 4243789))) (.fork (.fork (.fork (leaf 57285435) (leaf 4440525)) (leaf 123710025162911)) (.fork (leaf 55073325) (leaf 48933972287557)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 2163392811492445440261135065858036871672676356)) (leaf 931005867666333555936184696888)) (.fork (leaf 128106594902153) (leaf 4260119))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 112705378295877)) (leaf 68725718491165)) (.fork (leaf 434515632827) (leaf 53332555735117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 139105067032699)) (leaf 55253571)) (.fork (leaf 812149115309177476872504115208) (leaf 4391243))) (.fork (.fork (.fork (leaf 58384681) (leaf 812149115899509319876720754696)) (leaf 56138415)) (.fork (leaf 16079734143533146123) (leaf 683387635040034771392100712452)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 625)) (leaf 629)) (.fork (leaf 443643552467) (leaf 470624609051))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 931005867666333557036501762104)) (leaf 106115691372703)) (.fork (leaf 1104319288879598739917588643902) (leaf 132506252353741))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 127008828350631)) (leaf 639)) (.fork (leaf 48051224604) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 54843921)) (leaf 46440415236)) (.fork (leaf 48934106505241) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 4571571)) (leaf 52231030431771)) (.fork (leaf 448207512287) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 123709622493337) (leaf 452771472107)) (.fork (leaf 457066963705) (leaf 48934106603545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 30239321546759)) (leaf 1168690358493065901385463300184)) (.fork (leaf 732911281978543932467369525284) (leaf 4342113))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 137996964618331)) (leaf 1054795642494563965795006758954)) (.fork (leaf 631) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 119311307448473)) (leaf 136904835801289)) (.fork (leaf 70926889607261) (leaf 442032743119))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 110512261243017)) (leaf 4309293)) (.fork (leaf 61026049810471) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 52642485)) (leaf 70926620958785)) (.fork (leaf 4276505) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 435992208065) (leaf 643)) (leaf 118209782210711)) (.fork (leaf 30238247673863) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 4424089)) (leaf 673482905652376172523805573128)) (.fork (leaf 25840603750407) (leaf 132506252353743))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 103916265447477)) (leaf 440690401997)) (.fork (leaf 24740152582149) (leaf 92919001391241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 1049828770395719859609753681960)) (leaf 70926889607285)) (.fork (leaf 469013799703) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4563499) (leaf 53332287234073)) (leaf 4210991)) (.fork (leaf 140204578824383) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4292989)) (leaf 51944013910)) (.fork (leaf 35737416622125) (leaf 437737251523))) (.fork (.fork (.fork (leaf 49796268086) (leaf 1188490447982663666200514658400)) (leaf 812149115899509319876720771140)) (.fork (leaf 132507057627309) (leaf 4456895))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 1257824460501553204927940493436)) (leaf 693292364427837485998026178568)) (.fork (leaf 4440475) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4571583)) (leaf 87421577486363)) (.fork (leaf 101716973494325) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 4571575)) (leaf 103915996995637)) (.fork (leaf 464449839883) (leaf 57252663))) (.fork (.fork (leaf 53565813) (leaf 4571563)) (.fork (leaf 99517413531813) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 47830836387863)) (leaf 4210987)) (.fork (leaf 51407077454) (leaf 55777923))) (.fork (.fork (.fork (leaf 470893077275) (leaf 117110136348821)) (leaf 599)) (.fork (leaf 123709622509721) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 46574649350)) (leaf 114912724066449)) (.fork (leaf 53008689) (leaf 4243813))) (.fork (.fork (.fork (leaf 122) (leaf 51129505521691)) (leaf 121510062301261)) (.fork (leaf 121509793341517) (leaf 4555249))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 56154801)) (leaf 136905775440087)) (.fork (leaf 55528894341157) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 53332555702301)) (leaf 4456945)) (.fork (leaf 58384761) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 58219437)) (leaf 66526426882133)) (.fork (leaf 132503030833297) (leaf 24740957921293))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 55531042086981)) (leaf 1109271653573446052925511303232)) (.fork (leaf 35737416605737) (leaf 136904298930391))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 50064736314)) (leaf 52822711)) (.fork (leaf 673482905652448238364382035976) (leaf 4358465))) (.fork (.fork (.fork (leaf 4325757) (leaf 69823216607263)) (leaf 53331750412365)) (.fork (leaf 112711552868493) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 130306155323469)) (leaf 67627683438675)) (.fork (leaf 4235779) (leaf 817101480593356630685620125706))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 70926889590881)) (leaf 476799378221)) (.fork (leaf 54532587) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 66524279136309)) (leaf 439079592649)) (.fork (leaf 137997233119323) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 53926305) (leaf 836910939368709853920291733522)) (leaf 54680061)) (.fork (leaf 136905372803273) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 4407755)) (leaf 1109271653573455062324326301760)) (.fork (leaf 58384693) (leaf 56335047))) (.fork (.fork (leaf 130307497500845) (leaf 139103053717709)) (.fork (leaf 29140078370853) (leaf 16084238292916330507))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 95118293082253)) (leaf 68725718556749)) (.fork (leaf 4489697) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 990414902064898750246649167888)) (leaf 1049843277800734667185996464168)) (.fork (leaf 52212482138) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 67626072694811)) (leaf 955748349207967563039883952259)) (.fork (leaf 140204578660475) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4538779) (leaf 135805726941411)) (leaf 97318390243373)) (.fork (leaf 473846227747) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4374837)) (leaf 66526426865737)) (.fork (leaf 58203051) (leaf 105015642742935))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4555261)) (leaf 69827243728959)) (.fork (leaf 1223161534422098876556561989742) (leaf 4506027)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 16084304263614980227)) (leaf 4473241)) (.fork (leaf 53823291506) (leaf 4505999))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 53975463)) (leaf 43488321625)) (.fork (leaf 940910596906454227163330347068) (leaf 42280214599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 451026428647)) (leaf 98)) (.fork (leaf 53205321) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 35736342732825)) (leaf 4424093)) (.fork (leaf 931005867408065628105368862776) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4440571)) (leaf 4358525)) (.fork (leaf 4374789) (leaf 4456873))) (.fork (.fork (.fork (leaf 4571585) (leaf 4260113)) (leaf 4260225)) (.fork (leaf 1129071441495703231432567619656) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 76424849481731)) (leaf 4587989)) (.fork (leaf 4530727) (leaf 4227345))) (.fork (.fork (.fork (leaf 476933612333) (leaf 464584073995)) (leaf 1129071441495734758279361364040)) (.fork (leaf 55530505150469) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 136904835915945)) (leaf 111610833232003)) (.fork (leaf 4456905) (leaf 4334095))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 4473257)) (leaf 58384727)) (.fork (leaf 4407759) (leaf 985452865374135659451705769998))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 51132727140421)) (leaf 46732801122309)) (.fork (leaf 4243837) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 68727732084829)) (leaf 452368769771)) (.fork (leaf 1228113899115946189564484649072) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 14844950634499)) (leaf 448073278175)) (.fork (leaf 53332689936415) (leaf 47830433718279))) (.fork (.fork (.fork (leaf 4424185) (leaf 99517815234611)) (leaf 435857973953)) (.fork (leaf 970605443289509498214958530568) (leaf 53614971))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 1163730740281207899548793618518)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4571529) (leaf 4456863))) (.fork (.fork (.fork (leaf 4325659) (leaf 138005287166179)) (leaf 53582199)) (.fork (leaf 4497955) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 445120127705)) (leaf 58383297)) (.fork (leaf 123709890896077) (leaf 4440469))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 4489665)) (leaf 4538755)) (.fork (leaf 114912724033613) (leaf 648721082183211673325238550535))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 688339999733990172990103502854)) (leaf 53332690001951)) (.fork (leaf 1010214688548219814063071363096) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 4489723) (leaf 106115557138605)) (leaf 871577492225609516479488393296)) (.fork (leaf 136901614297269) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 53221707)) (leaf 436126442177)) (.fork (leaf 136905775308983) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 53332287348761)) (leaf 54335955)) (.fork (leaf 792339658304644129070137081888) (leaf 58384687))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 43431850270727)) (leaf 140202833862815)) (.fork (leaf 990414902064898750246514917392) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4407775) (leaf 132506252353737)) (leaf 4522465)) (.fork (leaf 747768374289135386171611070478) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 4563499)) (leaf 56892171)) (.fork (leaf 123709085556881) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 69825498701855)) (.fork (leaf 4505993) (leaf 70927023743041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 39058595863)) (leaf 52229017165851)) (.fork (leaf 1044890912811712427400822308902) (leaf 66528440295513))) (.fork (.fork (.fork (leaf 42817151055) (leaf 58384737)) (leaf 95115071070253)) (.fork (leaf 437334549187) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4243741)) (leaf 45631544647683)) (.fork (leaf 50601672770) (leaf 39192829977))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 112713163448397)) (leaf 55433817)) (.fork (leaf 131407143526567) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4440477)) (leaf 56171187)) (.fork (leaf 4473239) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 4456841)) (leaf 25839664226311)) (.fork (leaf 48856629288) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 673482905652448238364382052364)) (leaf 445254361817)) (.fork (leaf 31339638497305) (leaf 58384657))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 585)) (leaf 136905641074869)) (.fork (leaf 615) (leaf 713101823203226734181090525200))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4407723)) (leaf 44535388905541)) (.fork (leaf 851768033450251791294590943256) (leaf 4440451))) (.fork (.fork (.fork (leaf 4260137) (leaf 86322064891931)) (leaf 85218258313243)) (.fork (leaf 70927023611969) (leaf 140203907735759)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 454113813233)) (leaf 131407277777123)) (.fork (leaf 56187573) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 4506083) (leaf 54499815)) (leaf 56351433)) (.fork (leaf 56531679) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 127007486189767)) (leaf 43432789811215)) (.fork (leaf 99515801968661) (leaf 54483429))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 4374849)) (leaf 14844816416771)) (.fork (leaf 138003407855771) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 85221748859011)) (leaf 99513654485013)) (.fork (leaf 4325697) (leaf 26941055115281))) (.fork (.fork (leaf 67626206978075) (leaf 18144022437911)) (.fork (leaf 54494462076) (leaf 4456951))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(monoC true 20 7 (by decide))⟩,⟨(monoC true 21 7 (by decide)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 881482221023039860632889884708)) (leaf 137997233119347)) (.fork (leaf 453979579121) (leaf 43085619283))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4440501)) (leaf 123709890928845)) (.fork (leaf 4260169) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4227369)) (leaf 58384685)) (.fork (leaf 112713566101581) (leaf 4424081))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4309321)) (leaf 57269049)) (.fork (leaf 1228113899115955198964373258352) (leaf 123709622395033))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 35738356146207)) (leaf 4555181)) (.fork (leaf 136905641205941) (leaf 128107668906121))) (.fork (.fork (.fork (leaf 56367819) (leaf 18144022454287)) (leaf 106114751766697)) (.fork (leaf 4555177) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 140204578889967)) (leaf 136905372803301)) (.fork (leaf 99509359501333) (leaf 69825364353055))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 4456849)) (leaf 48185458718)) (.fork (leaf 1010224360840251973481320841240) (leaf 4522393))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 85222151577731)) (leaf 121509793849421)) (.fork (leaf 70927023349823) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 51809779796) (leaf 443777786579)) (leaf 473980461859)) (.fork (leaf 99517816021045) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 105014032031887)) (leaf 122608365592731)) (.fork (leaf 4489725) (leaf 4342033))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 106115288703129)) (leaf 4325657)) (.fork (leaf 1044890913106887354177939357734) (leaf 4391293))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 970595771292620742025836265480)) (leaf 4530727)) (.fork (leaf 1247920940039705221736103870584) (leaf 55990941))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 58384705)) (leaf 132505178595473)) (.fork (leaf 871577492225609516479488393248) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 56875785)) (leaf 990414901474535384244131266576)) (.fork (leaf 4588027) (leaf 54319569))) (.fork (.fork (leaf 56548065) (leaf 66526963769417)) (.fork (leaf 827006209981051255601953816590) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x96c1424bc396f21c5c1424a4d949a2de25e0cb7904de2dda5dfc41716f12ef605d8b78977725a45bc4bb98c6e2de25dbc2ed16f12ed63d48b78976719a40df4bb18c36138429986fb0472216c09f87ff11160fcc0384baf8f160a3a5d5c013173b0d5c2634b6b96d62d9c4da80330a7e0ae4163824702ce19dc5b74b9b867a2ae455b8b9b0e2a25b42ab89f3171619345ce8490975b21c431a84f7174a2c8c2ae8403175a2d9c4da8b6b16462c841238167174619dc1838b6f082a0b1c1a4853f0886098408d8baa975b0ae41c38a79058d2eae26081dc974b21445908ba49753094c3888b0f1626215a5d3c851174b23040ee4ba396ce26d454c8a95048e059c33b8b6c974325445cfc55713192e7645b83d297372e2419e80a50e2a1a2c2ab85df131a2b6c1138b949733167c2ae840314f200cc1c38261058e046c58f84c103b92e5e47a85d504ed2e564928b9513d227ac44d849100f610ea5cacb65109603843af807b113627bc2484b7d96ce26d412381670cee2dca5c9cb8f17122e4c27489510aae20240528b75131a089c03d8b7d0922287456a827296fb188c27489510aae02944048b7c97272e245c7880909d202945108a27172309cc56885de971f188c5c4c1eb171b1f34113892517162e344f589ef17112e365c6829b0dc61f34187822712da01ec55a8490971b038421d884b16ca27a444d4b8b93da27c45c4cb6511362e1e3af884a970b0ae41c3840297070fe456e8ad7138e00c42e58b818bbe28741394b7f87a612425bec5df16ea2b6c4c68491044e01ea5bdc22900b52dde4908b7696f317e45bbc6fd07c52dd65ba8a1d144a09cc569896c96eb177c5688ad904e6287c4b64b73969a2d445b8c3ef15221c225b7ca93152e2db61f78b4b0e112dae4a18b6991b62d9e4da832896cb19a42b94b638cf614225b0c32b0a112d7e3fa850896bb05ac2844b5b91be14225acc1d70a112d5e109850896ab1424489819a96a71424143819a96a31424214819a969f1424419819a969b14240d0819a969714241b0819a969314242008744968f14240548744968b14244ab8744968714243148744968315a42f44b3f83f617a259ec3ab0bd12cee02885e8967326842f44b3790e61d1259ac5490e892cce0ef874496630e3c3a24b2f80721d12596c9870e892cae322874496531f043a24b27895e1d12592c69d0e892c8e3a28823084d2c863a28275084d2c7e3a28739084d2c763a28971084d2c6e28481b701912c66284836f01912c5e284801901912c5628489d101912c4e3a2874f06b92c463a2842d06b92c3e3a280d306b92c363a2883906b92c2e49b85e896130b6c2f44b078f3a17a2582c4810bd12c0e08e85e8960322142f44aff8abe17a257ec3890bd12bee2f482fd05092be62f484a105092bde2f4813505092bd62f4858705092bce2f483c505092bc62f4806b05092bbe25f80c895db05440644aeb917e0322574c59d01912b9e37480c895cb0dc40644ae388260322570c0c912ca20b256fc0c905d220b256ec0c9091a20b256dc0c9112a20b256cc0c90ad620b256bc0c903fa20b256ac0c9075a20b2569c0c900a620b2568c0c9134620b2567c0c90eaa0d72566c0c908620d72565c0c901aa0d72564c0c9107e0d72563c6890bd12b1619d85e89587201c2f44ac186ba139c0644abf86ba05e40644abd86ba23bc0644abb86ba17240644ab986ba22340004ab786ba07d40004ab586ba0e940004ab388d2066a558c54703352abe0ed819a955b26140cd4aab8606066a554c91703352a9e145819a954b1d340cd4aa38856066a550c19b13c2142254fc19b0d46142254ec35503352a6e0cd890b0a112a660cd827b0a112a5e0cd841f0a112a560cd89790a112a4e0cd82f90a112a460cd87b50a112a3e0cd87d1084d2a360cd84bb084d2a2e0cd88bd084d2a261ee8284950f021c1424a8592620a12541c76f05092a062ee842694ff09c42134a7d8e6a109a53dc4270ae21d1253cc427047a1d1253bc19b023e20b253ac19b110e20b2539c19b0ac220b2538c19b03de20b2537c9c5050929b6461828494d7168c1424a698dde0a12533c3db05092996300828494c70aac1424a618ed60a1252fc28500de17a252ec285122a17a252dc5ed0509296614282890bd1295e14280cd0bd12956142850f0bd1294e14281a30bd1294614280090bd1293e14280c10bd129361fd8284949713cc4164a49830620b2523c8f9105929162ec882c948709a44164a41881e20b251fc0b3105928f64af882c9477266c4164a398cba20b251bc31d105928d641686f5019128ce4168085019128c6416892f019128be302882c945b20b43b680c8945720b407780c8945320b429780c8944f20b41bc80c8944b20b401280c8944720b44de80c8944320b419880c8943f20b43fc80c8943b20b426e80c8943720b42478000943320b40938000942f20b444b8000942b20b42b780009427050c1424a1191620a12507c59105092836110828494171b6c1424a0987960a12503c00100ea20b2502c001123a20b2501c0010bea20b2500c001052620b24ffc4c3000127f62d0800093f708b400049f98dda00024fbc00110ce0d724fac1d5000127ce00087b906b927c600088a506b927be000858506b927b600083c306b927ae000806906b927a6000891106b9) (ReplayFast.packedGroup 6 0x1d426aecba509ed356e63b87009ab316bc3b9821a9a2f345c4384d57899a355665a85da9aa720ec3ab85009aa302641f78b670c21353e22e87090fe20fb25b9c4d7048e0ae4346838708ba0b1c1f685bb0fe22dca69ccc830b3e110c1a48635082a13dc18388511a721baa699cc651a65338628b8ce099bf064c66f4b6b96d6006a5c7c241171d2df65be826c99c7338c2604d4d8c620d5c1034b6d89ae2db269acd3510c933be4ac89c9058d33060f0858f08660d4c39d87af0776133c6608cef05661b642ab854d051e32cc6458b9a9a97000c23f86a49a930a3c6a3c54d0db135165a18b47060132f661d8b4116ee21ac65e82bf1a870d5c2a24d418fbe34fe23f80029a7b31bc3418aad039534ee1c38d169a732d3c5aa83ef058e21c42dd86b308ba27244ac4d378ffe0fca69ac7090fe21c0a699ca8b151a0012698c0b51a5f04ac1af4acf98c62b3a660ccc1171d34b61ab86309a3b2a5c5a78b5307de1c2468e887096df135c1f685bb0fe22dba695c45d16db0fb42dd87f116d934a613386129a4f317435d4d1b86ae24b2641cc83058e2d34438855d1a360fba692c2b30d1533a65aa8ce9058d348e264844e9a431e0c3624cfb8cfe33ea68fc26712c1347663f855d1a3716ec201845d0d19346635986ea9a2f100c2ae4cbf997e242268acc3b10d52e2e6068b8a9a270ee41ba82ac9a230acc0968d0f80c216da686c12d1a17018446b4d0992ce26925bec9d516d70a940a98ce399c609840198b6b16fa0ae267bc09b0ffe33dc42d4d078cfe1c32682c3f9067a0acc676cced0b6d340e33f83af1a0316bc2274cff99aa18c267ec67f06f633ea5d3cba7103200da67dc25100e12da61c38b69013133e647b879a99ef16bc466844f027e19fc6798251051a01c267ac4f10cc533ce4c18b790c8533c639d87ae99df2544274845511ae33b6030883b025a1d5c280841899d71064096806099d32d3c1f78b8590e22d9c5c2855c998333041204acf959e2c4c58c8b470349339e4848ce58dfe02fc2bd89ae99c7046c4384ce18bc6337e4b982090cde0f945c74cdd98fa115437f89af0af602fc48480d70db207842a6858f08661d5c1a985010e7610643d7812d077601840b185b7127e0acc018868b07f2254408a855716ea22dc5bf896d131a089c659828e99b7216c3ff4cd989e2067266bcc990d3133561ab888299a711fc08c4cd18dba04ac0814ccf907606ac3ab8826999333244f4889b08762e4c22a86ff135e15ec05f890901ae20ea666ca9f078d332e0b08a3d047533265b2884b01c22e4c22a86ff135e15ec05f890901ae20ea663cc8b12d9331637f883b135e035c2bd8909017d330e2ab871504e533064d7857b017e242465fc0d71075324e64989e6997b3194146888b180e04e265dc35f1962064265cccad110532de47b8718996b0d94095889c971730cc4154b7f93e62dfc5c54b75867a19341cc855712a21c543458b7499672adc5ca4cb191ee06c2657cac5168210e417b8798995b0d5c4f34cab8f06254a654c11908fe15da653c1bb109e257436284cc994b0dd41f34ca391ee0d92650c9530f06277a64fc4f10a29327631f879899370b9c64cc78303b1325e362889d12ba23dc42783650376305c2ed4c958c62324e1ab801299230da423f800c97372ae455b896d13e628945c5849117360f4c5ba88b70d16323c3264ba1943a287c2ef896d0d162e82647c9510aad32365c484e908aa0632645c98d044d2e3e0c6886102f62e3a644c3ef058e2d9c643c2b9070d321663f87089907091c15c8387080615744384c8188ba16ec1f74c7f936a19da5b3cb6702cd2da65b4809498fb20245c74b89814a2e225c6c881171931ee33488d298f318341584c778eee114263ac0f510b931ce29c81cc98e30e040164c6f93861a12636c339100931ae272817498d323b42e34c6784a61c42632c3f50141318e4a5861e98c30b343c84c5f88e6043a62ec393007d316e4c4864898b30c2c3e34c578966051a62ac8b30b25314e11286e098a30f3c03c4c4f81ba2112626c51b0369312e4e7868e98930d044074c4791ea1752622c2650e492dde0bf8b769887173c5bb4c4184be2dda61fc71f16ed30f633486d498772ddc1f085e898732ddc04685e896172c2c5bb4c378a6a2dda61ac1c916ed30ce1be8b76986300a45bb4c2f937e2dda616c68116ed30ae19b8b76985320045bb4c2789c62dda612c17116ed308e14a8b7696f32ddc3ac8b7898432ddc21a8b78983f2ddc06c8b78983b2ddc4208b7898372ddc28c8b7898332ddc0d98b78982f2ddc1b58b78982b2ddc00a8b7898272ddc4e58b7898232ddc19f8b78981f2ddc2758b78981b2ddc1f585e8981719a40394c0992362dda603c5f116ed30161488b76980719a443f4c018cd215525ffc669072d2ff6334848706b92fee3578b7897f30e745bc4bf7808e2de25fac99116f12fce3288b7897e30c545bc4bef96f200bc1424a6f94de2de25f6cb790d0e0a125f5c94d16f12fa63108b7897cf0b3c5bc4be58f262de25f1c47516f12f860888b7897bf21ec5bc4bdd8aa22de25edc1e516f12f661ca8b7897af2ddc3488b7897ab2ddc1a18b7897a720445bc4bd196f213bc5bb4bcf96f21c9c5bb4bcd96ee10245bc4bcb96f202bc5bb4bc996f20b7c5bb4bc796f2265c5bb4bc596f2)) (q (ReplayFast.packedGroup 6 0x2e4c659822715722adc26b8c7f12fe243c384883b0eae140420c812d031a018422a8d0519ba33042db81150bbe0acc6e18b9b131a155c23d8dcf1bfd380e2dd83ef15221c2441d87f10eae08444bf86a90a021064096818d00c211546828cdd198216dc37f81150bbe0acc4d78dc3173615ec4c680bf0aae11ec4138dcf1c0631546fd8903185e187461887370356026407184f90102371a701c83b17de31ac3a8829d1c0629546668bf9124604fa701c58f0eae1bfc4d785010832125c1db885f13b1380614e8a6b076e292c6fa4dcf94ba2c0c5848b07069e18e46e787509bff17dc6ff8dfb185e30c439b809901c602041bf4dff8bee2e7c04d81e1115e1b6401e83f30ea22fb414e8453076e0dfc01586c314d631a44648c611bc218e4038864b192937ee62a85da9bfb37f429689bb1bf537f61f785bb18fe1c24470832f1bf71d4404c8b071862176a6f9cdf3173e1b6401e861b09c214cc045866515ae37c418382eb10e22d9c15c8d89103200dc27b8967134a1bec42d87ff0136078445788ff1ae218445918b570b120b8c1a68c391bf62e7c0f088af1ae2117461c8c7f0b760fbc29689bb0ea202645838c310bb537ee38488e1065e02643a88c31160e176a6f9cb9f0db200f430d84e10a66022c3328ad71be20c1c175887116ce0ae46c48819006e13dc4b389a50df6216c3ff809b047223fc6b8845d16462d5c2c482e3071a18946f98dfb03c2163c6b8845d15a232cc55c8ab715220fbc41d85bb09ae243c0c68d0519ba04542ef8dc30bee37d431c8ac3193937ee3848c7f1bee16ec54483ee993b2c445868c9c9bf32c4c586813f1812310c2524df787da2c4c5868c7f0fe216ec35483ef17de33345eb8bf9027e30242524df58ec223640154df3973e1b6401e861b09c214cc045866515ae37c418382eb10e22d9c15c8d89103200dc27b8967134a1bec42d87ff013607842c7823911fe35c422e8b2316ae1624171838d0a4e30e45688a3119662c4c5868ab9156e18ac3e9848307de04fc2dd8cf31812135c63f8c69121e1c2441d818d1a0a337408a85df1b8617dc4e0876103762b0c31c4df195a22a541f78b9f0db200f430d84e10a66022c3328a9910761c246f88c7f11fe16ec22e8d709be32b5c56a8ad30f4e0bac4d283070df628a40c6885b0bbe1ffc04d8cdc9bdf31945898b0d0242310c3de4b9988862e644384ded8be60d4a641ca9b15322a546414deb98a222d25c4cb8904e52e0662582369bbb29ec5e18bcf1bb931f65f680f714c60812646c18d15ba2b5c22a8c8d18fa2e0266fc0d719bd37a667c81b09bcf28c40fb4de5962a2c6c3cc4de38df2305c49a4de18dfe26bc2bd80bf1212035c2c788af0eae1d442808be11a19377e4c685969bbb207c5e681a9176613641534ddb928a1b4452d4dd98b0212626ebc7c307bd37563d389a49ba71bec42d4dd1949a082a6e7cbed17c2016c21e83d517212da65b482c69b9b19a40f44dcb98723014563875d0375336e04d86fb19b5372662f8b0f16220ad26e3c46b179a185a5c5cc4f1715327659e8c9c9b8b28845138b9101f21bfc4d7857b017e242406b883a9b87010425b814b16fe0e644b64cb795fa1e6465b845e974b167c2218349017207fc0af82af004e171443a878b0e1a0a3c33f8ba5089e13dc2d78635075d3706070843b1096226c4f48b649b7f29e4641cc8316e72e146424b6f96de2dca6dec6e7076136ee2a6821e9b7326bc37f4b6d94f6313c5e189b1025e2514429869b17662f4440f4ba388ba29c453a8a9515322e8c5b68611050602645fa819e9a771404675cceb0b6d2e4619e89510e2a1a2c5c84d899b1234ec5d24db79616315440e4db596222c345a085fb0f31321e54d8ba3190e0b1a6d9c1e10b1d2e7e664818c97432c2c62a890296eb2b8456f8add15ae0cf45ba8ba1116e09cc5bf8715173e25b26d8c065179e1faa5b8cb53169e2d9e1238b6718fe2dc2673c0d719cd36be23f836897171f2c5c54b7b94de31545318be508962dea6d6c423183224326d3cc5517da369a6d5c7870bde04126d4cb3d188e2adc1a6800d05c6099c4d683690232241c4c98c450e5e23526d3c84d17c615d2649cc0d1056324c5cb4c959b2e32545cb4cb186ca32c45cb4da5989604126d1cc6516262c3467989ab1a4334840ec4da1989a0efa6cfcc4714ca153c0b04d9d915e1d426cdc2470c21366658585da9b2f2c3458781f89b2b30ec21c8b4110d5364e17189dd1649364658587e30315363e0b1893e9b1b3154585881c9a070d5c4144baf860e2df40ff815f055e009c2e28875175e1c345d68d02970b2d2c5a883ef170a0b1a6c5c3b10dce0bba66accd5105136265918a79058d355662a8b0b1aaa13326c3c419092d3616669800c9b07115463e85de99a333446114d81973a275a6abcc55161610e46ab4d1d90e22d542ae8d1d0805343620c8d0d069d35fe1ba809e9a3b2d4c68e4d7d980e222c3034d1d9a3a2a445498709058e31fc674c387048e0ae268ecd1d19d135ee4458cf69af32fe44f14d7589ae35d26bbc45d07da35d62dd87f116e135c64388b23164235c40de4d738f3e24d26b8ca79058e27240ee89591adf1acc1154d6d8df603c26b5c2bb00162a726b4c85109ed359e5858c55103935965868b0f0d71358e63289e29ac313c40d34d5f8962) (ReplayFast.packedGroup 6 0x3ace45b8b6587a62d925b6cc470c62103400984fe99a331946688138992b316c64a4ddd9bba2db26abcc6f1aad381e6278e069beb31bc6fa4da398de368a6b9cc4b1ae536ae6258daa9c0731e47014ccb988e332a758cc6f135535f66258d7c9af331946bc4c6798ce1182757cc6500093ab6634840a9d5731d44c94ea998ea1ac2753cc750ca93a9663a839e9d4731bc02e4ea198de0c8a62fcc5f05693a7e62f84569d3b317c3be4e9b9896252274ccc47120d3a5e62385e09d2b311c4124e9397821cca748cc69045d3a3e634815498a331440864e8d94661f52745cc470fc13a2663380209d0f314443c4e8598961e1a741cc7909a53a0663284a49cff30e40dd4e7d98f21d0273dcc650f7939e663283009cef31bc3364e7598de1f92739cc4b07bd39c662580889cdf31bc2664e6d98de26aa735cc6710ad39a663380ec9ccf316c1d34e6598b62672731cc5b03f1398662d804e9cbf312c3034e5d98b6159a72dcc791365396662881489caf31e42f24e5598f20312729cc6f1381394662581049c9f312c1614e4d98de072a725cc6f0a6d3926637837e9c8f31940cf4e4598f20c9a721cc790ce5390662d89329c7f316c1194e3d98be0ffa71dcc6f0d0538e6637802a9c6f311c11d4e3598b616aa719cc5b0ded38c653d881e9c5f311c4674e2d94662052715cc47099538a662385b09c4f311c0b04e2595421e12711cc5f0b99388662f871c9c3f316c35c4e1d98ea012270dcc470321386655089b89bff2fb46ff4e17957a31143f34dfb961637ea70acb1718da1c4a63ecc5518f92e865828ba09bcf29bc6f34ba398ca2e8a6e8cc4f1ba1359e6178d669acb316c6b24d9798b6365a6cccc551b3135166328d4499e731946794dad98f236b26f1cc4b1bc5302e5648c0a97672f0c5d94ccd97de33326d8cc791b61371e6258dc69c2731944188bd10a192e2e5808b8a9a7329e469c4b6796ce0ed2708cc5b07d2063c4994e0f98ca29c453a8bfb104220c2706cb0b185e37ea705cc75062d382665b8c211b29381e5268be7136132de61d8ab716222c345a08caf05ee2b1421c825d196e144452785eb0a1534a609f88cd10b5365654f8b11161a32bc6ca8d2907f9381623f85b89b9f312c2f0801306d20d5c23f84c70aee24d457487e49bff315402d823f0ae9378663887709bdf301c6f74b9196fe155c5c882b3031934ee5918b211ab53446628878e96eb2c2431f8ac5172d2e0e62884709a8f2c244eb8b0b1bf5323664686d9107607842a6858f1a8e2e0c3ab8227022a14045ba84191a2206325c1c83b17061d5c69d877a9bf30d5c3874aa990be298c6d34dfd8956216c35e86fa95cb2b4c56a8b97192a1a7c6fbcbfd06ea1e825cdc69f13be0dd43c1882f0a822bf455f8a4f0a15370e55f850a9b830a6c6e04d8f8e761ebc1dd8d8e9b97009c1578b7182be2e660ff8b7d96fa02e41a48b9905722dc42218dcb0b3d3386670883a99cf0d2420a4c8d9076339c6464cdd8cca34160458c7f8a662ebe270861b170d2e960a089f793ee2e946418bae9b97320c18349f79a3a2e925c3c03d0db22e7a664ccc90db2153455c828e97272e4c0c64cc9999206325b7c68d16de11726a3ccb3051d322e6458d47170d322e55b828e9727370422a8b92970f33240c64b65970e2d926e2cd891b8a155a6c4cd89191627dc5ca4d8993e625b45b3cb671b120324463835c9b13362441687fb0191362600088e506b92d9e5b38d89000217041ae4d89905a0ccc0644b678192056c1ae4d7594c2313c52688f117b615f26b8cc7105c21e7c3b84df198f209fa5bfccb3044e2ae455b864d131a22dc5bf896c9be72c8c56b8b570b12229c171895d0f5637cc62a834d18722b445838dfb1206187462983b29be737cc5cf86d9007a186c27085330116199456b8df1060e0bac47f8d7108ba35d4354835b12fe0844367887116ce0ae46c484f712ce269437d885b0ffe026c0f088af0b1e0fcc078823900aa18445918b570b120b8c0cb83b9071a0d6429388cb15a237045c98cb3044e2ae455b87511b962e7c0f088af0ea2163c6b8845d15a237045c98cb3044e2ae455b8c7f0b760fbc41d87570a021064096818d00c211546828cdd0b6e04542ef82b31b862e6c4c6847b1bee008c5724df79ae2117463f85bb07de2fb46fb8a891bf937de6b8845d18fe16ec1f78b13161a2a246fb8aa9080e04fc6fc8cf3013231a41d18be509a61e240384dcb8e1220ec3ab8501083204b40c6806108aa341466e85b7022a177c1598dc31736263423d8dcb10762e7c457875102da2b926e5cdcb17ca378404c4dcb88a62fb451886c3109a372c39b4cc19b822e4c22a818c9c072fd415484d295cb02643ae8df91bc22b9463482e10fb61cdc255884d1772206c1614ae598de19b4266894118c21cf410d863908de10f45358a0d119d37862c787570dfe26bc2bd80bf104e2f545f08de117c62f646068b03038e141c39b81ab05c230146d6839107bd37f663580df199a2fe409f4d759aea0fb26f9cb2318722b5c5ab858905c60d344388b9f0db200f430d84e10a66022c3328df1060e0bac47f8d7108ba2d9c30882b91b1213dc4b389a50df6216c3ff809b03c222bc40c80371be637f45728c6b0b1e08e41f68ad11b822e4c659822715722adc7018b9f01360784457858f1b82))) (q (q (ReplayFast.packedGroup 6 0x2ad431c864d02952ad655a8b94a02737b46c750118b1e354a807c69f00263cc45ce8da10f862e02806ca2914462e42805cf9315a2330a63dca2d14562d9c1018c7aa0132a6454a84d71a55401e8038a2b1452288c7c98d2515b62b645688b951986331a803ca2b1446323c5c4900595aa2b4c6638b949b9f31bc6e74ca7946230e46534b6580b2124444d896d0c7209643cb86ab16c9380662a8c6f1c01325e62a8b0b192d31ee02c8c7aa00716646238a6b1b4e362c3f04c939602313c6494d55960e31bc6aa4eb380b2124444d896d07323aca800c0590922226c31c804116c9375e6258c291bad3ffe5f68c55070615d27fecbc70b021ad432c4d15953e04ac4a38d149ff711fc3a38dc29ff32f1c05e88890cb13fde52780bd032a25d27facb490a2223cc0554e7f946214441518e7e9fe72d241ba840501553fc61ba882f1b853fbe5e38615009619627f6ca4f0c2a106c4ba4e31978a163434d8e309fd72f1c2c683a10cb13fa654f878308c634527f3cb490f061c840554fe58f06032c6e14fe394621e0c4278e7e9fc32f140d48e309fbf2f140cc8e309fbb2f1c0f886589fb7293c13c89749d2728544808e929fb32a7c0808d149faf2a7c15f8d149fab2a7c04b8d149fa72a7c3098d149fa32d242e880aa9f9f28c42938e7e9f9b28c43b28e7e9f9728c40738e7e9f9328c42208e7e9c072fac7014cbb9602313c61a8ac5181a311c325849b10b232ec1404d9198aa364265eca9f0bf632f27e3cacb18920b226adcb451ab53f165268c4f07793f0e5268c4f0d91349e5268c4f136129de53b8d269f8329c463584ec9f7f314c0484fbd98d62c542ca4fbb9892285c41b4fb99892285c0684fb797da31543614fb597da315402d4fb397da31541db4fb1949a313c4d84faf949a313c2be4fad97da31541024fab97da31542ba4fa9989a083a7d3cc55161613ea7d2cc551616240a7d1cc5307653e8662986c09f3f3154585818a9f3b31cc1a34f9b98da2c5c12a4f99988a2af446a4f97981a313c4154f95989e30341404d87989e30342834c5d9622317458d872a98c7318c50d897a9a170164248889b0c9a3aca605cbc10f061b5c6054c3d98ae2c3461e4ba5907606ac5d285f30d41337e41d8cdf035537b641d8ba51bd93ad64ec834f1d6a342a687c9d91d6a343a6dcc9d91b0e36e2678c34f19e20eec2674b8f869e2e3c05f857a9a4b063469285de9b07360c0c64d8f9b1e06327c9c18d05660cf2670c18d08aa13a25d7c2730e6e172c23d4b8d84e61cdc38a8b8c973309cc2e5811499d333a41634d05860e12ac682896700a92dae183803716d61052673c3070886339a684cd09060d337666e82eb060d31fe63f8239027d348e09f8b991a452dc65b88609043535b610d8d6d175d372e14780711b9623a40844dbb851e1d446dd8ce09a0f0a3c68381089f2300c42ef4d359a6a0fba6cdcd9b01312df65be856d09553e3e35e84aa9a6f01c469b8b869adf21c46b781dc9a3334644384f8d91820772671cce303b93e2e01b84430d29357e01b8851103127de4fb8d5e94b71b9c2c58a5a97671b9c2228bb29f131b9c4cf4f878dce1ec25e9c58106da2f4a7c2c58101d22eca7c1c58104193e062c089949eff16043304f7d8b02092a7bdc58104312d5e09587bb16ad2c96095851316492bf6095845f15f93de609589e49eef11fc0d78b249eeb11fc07f8afc97fb11fc3948bfc9ee711fc0724f7188fe16b27b7c47f00693db623f86409ed711fc3634f6988fe0fda7b3c47f07f9308e1ab807718453d961ab80b117f93d8e1ab82349ec30d5c4094f5f86ae1d2a7aec357049d3d6e1ab80a29eb302f44238bd2945f02f43ee8a2e9bcf02f41728de69eaf02f44b74f55817a18f27a9c0bd04012a7649c883515393d4649c851d17a53d3e49c88a914b5333649c84a719993d3649c863a9e9724e417a4f498a22088c6114f478a221e0457e4ae38a2213d45714f458a2206045fe4f438a2225aa7a0c51112f93cfe28885789e7b144412b4f3b8a2223aa70cc375003e386279cc3750b122d5a79bc3750e622b8a79ac37502ed3cce1ba88fa9e630dd424e4f2f86ea26b2712c61505823892716c615068a38b2796c615046228ba795c61511253ca630a85b49e4f18541e44f258c2a1cfa791c61509693c8630a852a9e3f16341b18a9c9e3b163400b8bd29e3716342d48a2e9e33163410b8ccc9e2f16344478de69e2b16344298bb29e2716344e64f118b1a1d22787c58d04f93c362c686529e171cdc12c82d49e131cdc1fc847a9e0f1cdc4a88b8c9b8325b431c83990295377e4b686391bbe3702782c783114e2d5a781c78300222c92780c783123e308a77fc7830a822bf277ec78304d62b8a77dc7830c5e2ff277cc7830f913bde3c181849deb09247124ef38f7e3332778c8ab19993bbe09d8ccc9ddb1aa46664eeb819e2a72774c2fb17a53b9e10a8a5a9dcb127c52d4ee38246379a770c4891bcd3b7e3d18de69dbb15946f34edb8b06379a76cc157145d3b5e1e087d69dab1d9c5d94ed380ce2eca768c1c31c313b3e09b8b569d9b0bfc5ab4ecb89462d5a764c83d16493b1e1e68c229d8b21a457e4ec3830e2b8a760c8fd15c53afe2eb8bfc9d7b20344ac4ebb837a23fa75cc7ff01353ade1fc81149d6b1cec1794b8f935e2e3a5b2c4b716c9) (ReplayFast.packedGroup 6 0x2fe477650e5976a284c76d50e395123bb2870cb13161a003434c8f751932307c6108e7aa1bf2f9c0998a611f5e05f410190dd976e28441b38ed2a1b72edc10150d9979a3b6a86bcb53169e433e67490cf1911408e5bf90d3191d435686a8add2046342286acb7f191e354c67590d39a4a287482550d19aa2366c867ca91190943364e38baf1e12432e50e8f90a19329847034d979426256c76d50c794c6217c7d94dbf8a5a0cbc862cc85190143066348b9f16fe33048068f9317223c24860900d175a0ebc6808c69173e03ac4958081218a41348318cfb1aba078468b8d9d16de2f8c857897f121e36fc7db50c59b863aec5cf8cc116462c4c58690c519822e7c68b8b6f12fe431c68b8b6f02662eb41d78d0119822c3c5898b0d1d7233ec6e98d291a1233cc4368d1f1b2e11e43258e5d18e2381c68690b320dd365e24d8d96a18f07842c78d9d1aa62aa46dc50c59aba29e46848ff320c633bc6e98cf31d7221b40f08d1f0b1e36746a98be3217e2f2c6388e070a623432860cd5f2062345c6848b6f1ba604cc75c81e10b1e36746a990c120c6126c86180a71a5a2f2c63885311a1a299c70350c198d22c4c58687691fe633cc4368f67193941365918b11161a41346ae8d1714f22da41bd8bcb05ce32ac24d90c0a09b40345cf8cc1161e2c4c5868d091fe6374c6798eb910da078468f858f1b3a354c5338d0d09364132861cb11161a430659e8798a09b192c7314bcb961e2c3473384791cb942fe0998dd921761eb47da4a49941a332a700ca27141a29ac5f68e01144e28945068a6b17da291c52481e31f66080c09482ef1e9a2f0c7f68a5b0c1642fa700ce2f0cce1afc4d38f531e9a023c7da8e01179624a482650bf925238e2698cd311f2942f66e18ebb201242b285ccb231b863aec6778a6b14622e4485c810b10be42ec7d982ef1b7a38a285dc4d70a5a0cbc69550b98d9e29ac0858e28a16f32245b48c3f038e3fa485ac5051ca936fe8578d5d08a6292c71c862b1b7d42ce8578d5d121e25fc7d98453149638e43158dbea15f42bc6ae50b1a15a25fc5318ad710be354c7d9858f03c23ae46e98d091aba40c4857c52d065e36fa856cad716de345c6a98d5d19b7163c6848cdb03c142ae6e18ebb16fe28a48098ab520123e443678eb7214229ac5068e36a14b429485350a999d63e4a853cad116fe323c6928d5319d542965358b7f1982354c6758f931e12429435f8f4d155236e2852ca0d1995428e5888b0d167a1ecc3cc50a1957232cc800cdc113da27c44f99000a13f28345138a250d9e38ac0f18203213b2edc6b750979142426a80ecf931aa633aa818cb212061426e68f8f69161e2c346cb8e5d05a6300a84ccad7175a0ebc6808ad116fe35746af8a7921322c8c6e18ebb19de2b5c5d683af1a022b446348b9f16262c34679909b204a407475c89b70102374c80c90971f1d426e6348b0d162633cc4368ad716fe34246e98eb903c2163c6a98ceb1f263c244958d371ece2c445868b3d02621e6284ccff301d640747848d091f26374c6758eb91b66354a7f9cbad075e2e7c63f8d291d7b3af468450979886425a57dca65021638ba84bc38d02063de46a1846718722ae46189097056e218c6f98fd715f63fca84bcc311be1357e6e18b211f1a357a6e1cb9f1baa33746e98ebc9e8f3d1c52785110bd6370a84acb13161a2ddc7404d6f89fa3b4a7f9cf49178e3fca75dcebb164235ba849ce9b21233df43d64e6996262c3c734508f8a3e1fa4751508d95b62b6477d508ba026271c5158a29144640147c88adb15b22b445ca8baf198d42265dc8e84a10f29e45c2859ea10b320c2cf508386260f5c7515081826618647ef8bcf1f8941fe02c8b671e8941f6315852d1dd941ee61a8d86a0f339fc825507795aa2b4c5fe50059e1240145c65075963e338a839ca23145234945c4507187063eb2837c9f71aa541b65af8ea096c72d8c750506b95ba3ce2834cbc716920d5c13180aaa0cf395466a8e0aa0cb33846c18f0715a2249c5c450639a6e374c31a8d09075e32346808cfaa0c328244e98cca9d23358c7578e9108420c647928c629d23358c75784211d21417e6928b88970f33846c18ad117112ec65d88b86a0533e4c814505d99de346282dcbf9205d416621b8e48a0af1e7c0f98d291a6d41562fb8e48a0a72f8c728505197c23eba827c17d1f5d41367f6807f1bb5412e7c98cc2a09310f41ea90479f22330a821cf93208541166c18ce1143a2e22821cb8d207a3c1a820ceb7138e3e4450e8b98a07f27b44f88d0aa07b28746924cdd9baa33746e9903b9d72323281cc97f151218ac25c8eed179e3ed281bc5d3199940d65fd8fdea06728445df8ed29aef135c6bb503199c63e2a817ceaf1af210846314d35997e339275eceb920492a6e4bf84d71eae32046cd802317e23bca804d00915362a6454a8ebd19de2d345a88d34a05b3c245d78ad11f2140ae5388a731c9a1ab472550299e0e2e345688d24a04f28a46c18a2315a233845c4502583c235242c7902399da4032810cc051cbd405680a8c88a03f288c5c4901314523e446618b7f1a0e34942c78ceca03b404c5148f911e0e3c246928b7f202333ac6839010a0372b245658b80a0332a6454a90179b36354480acb4b19092ad64fb8d5319d628a45118c8f2017402c6924ddf9bbe)) (q (ReplayFast.packedGroup 6 0x32ac7a386c514ba2c1c737917b20de31a488a8cfaa2cf330c5cc90a11896357453c8d530b1e078475c8d1d175a0ebc6808d1716de084459187b322ce374c68e8bad075e345c5b790f5048a285c84f8c690ed20dcc7c88d291f1e147c2a98da2a2cf33ec8b390a11896357468b8b6f12fe2c8c53c8ce921ea29ac5f191131bfe2da45238c85090a3e4423b909722f9459e8378b0722ce31a41d184851a522da45dc917ea2cf357468e8ab9156e425c7609097001a15dc7d28aef1ce945ce818915f21ea271c5bf91732062459c87a89c722de45ac8508c051e1545ce8258cc317322ebc8508d530b1e07846f687b322e6343a8c3c37b1c1633fe67f8e5ca30b358473f9183982e37ea8c0ce0d20dd45fe5f58e50a2fb15dc73a517b941a091471b5179a12e15dc7375177a1ea2b448508eb71f223e4c61c8d5d1a2e2dbc4bf8ded158e1d7459e87b322d6430c6878c1f04ba2aa47a38b0720dd45d687c8e5ea2e7283475c8d5d1a3a2eb41d78d011a2e2dbc36790f5161e2c44532917301f609146ac8cfb0f3e45d46ae8d1716de1b3c8ae51759f22044c73a85771c0a3a746228e8aa2e729945068d5d1a2e2dbc3678e36a2e3101c776516f941a2b446ae8d1716de1b3c6f690f516fe45ac6878c051e1245747c8516d8f1a35628b5cac70eba428c8b4cf671f91459e3d99078a2bf35746758f931d6e457c850516582fa080a8afcceb16fe457c8255163985a37ea8b0cd751a19457e6758b7f191e2b446928d1716de1b3c6608a0d1b724576532915b82163a2a8accd611bf5399e298879f1ccd41e65bf904b1f263c246028ac70eba41e412e90c29a8335047ca4db19f1e189c6d851579aa6163c0f08eb91ba634245a78b532189455624d8e1aa07735b46ac903aa2a7288c6dfcd530b1e078475c8dd31a122d3c6df515192fe365c5e88bcd1f6a3edc52a8ab320fa2dca8a7cbf11d05446e5138a25225e371c5db911a9a6310745828c2d1a6145365138a250422427489182029a63192c6984dbf96a636fa86bd0d7221d452e5138a25213a080c5db9052a2932dfc68b90f716de374c4bf8eb903c2163c6a990a719d62aa475ecf931e1135b631a83af173e35b46ac8ebca24f2c245bf90f515a233ac8998f911e122f8c85e897f1646370c75d8a7919de37b456b8635075e34045318fff1f6a37fc853844b0a5a163c80b81e1174a3ae467d8c2b1ba60dec6848a2b145a437c678864b1ac945165bf8f931e122f8c5c8900d228e45147da8fb71ca629542298a4301e6182c3ba8d6b1efa18ac8938ccca28f04a47a6860b1ca638ec2fb862b1ad5292e3e98d1716de243c724897f164633a482a8a4b190a3edc2918b85179e41f28a2cb7f1f262e447848a4b17c63eda8a1ca6317c63ed28a0cbb520a6238c3828a79153944fe5de87231db544f662181031ef23952884ca230c6a0ebc75c8dd31a122c5458b9108a277120c6b1513395ae44ca89cca7314e2393286acb7f201a412c56b8d08956b2e7c5bf89f71b3a2ad40f08eb91ba6342456b90d4a26f43dc8868d52a26b43d44e38eb717323e4c56b8ad119d63e44899ca29221d44c66ac845919f544be5f38e50a25b2ed46cb512b826234c62988d659a623592894cbe91f61449e5e88e4ea23f374c6ae8d1716de243c5918a7919d234745d6911ea24b289c512821121ea271c55c909d16ca448e5db9121942235ba84ec1891b8d27e65a08c88942f283410886cf157238a46e38a03142e27e484e8eb2a23f447c2fb8437190a3e3c5c2865b0c562da44dd8e3aa23f357468b8b6f121e34745d683af164629e46748e4d1ca618ac2418b851a5232142b188e116d144762458e0aa23706241015119a0de33aa88bcb4b1f7943f675c90af1aba34745d683af1a0229e46f68d1716de365c1f48bbd19f634a444590fca22b374c6ae8d1716de25fc1088d1d175a0ebc5918a7919d243d44e38485098a0e8c5b48f8f1a522f948898a6b21423adc7858f9110362ee4727511397ca37fc7da8c8500462e12888cadd221f34246a9910d9ba6163c75c81e098ff31ac28f8edb177a31fa885c1e10b1e354c67550a99d6e354c85451099416318458981b91db62ef47518d2119ed41866608b0f161a398c72e898b18e24182883ccfb03c143664bf8a6b141643647da510598d6147c76d8bbd1a51440e68b8b6f12fe2c8c6748a1f16fe2ae46598eb71e1237045da8be314d6282c76d8fb51bfe2a9c5b94e2b9c5633c2880ccab0d8943fe1548b68a09b345c5b7897f19062eb41d78d011bda3ae46e98d09206223240b98cfb209a05cc68b8b6f12fe43d45bf90ff16de25fc5f18fb514c6343a87fcf091f22431c687504d98aa31a45bf8f931e122f8c0758081209a3ed2878cd2d1cb941866868e2b97c23ec2523c97f0d9e29ac5068e8b148e38ac7d59061179a3b4a54ecf4d14462ed45f18f171f6a37fc5538a9ca1fb2c8c6e18ebb19de33ac877897f21fa3ed452e8a6719e230cc4c590f0a1fb2c8c6e18ebb19de33ac8778bcd1b2d43ee2a78202a1f32de472a50f79906347468450f59bda363a879cd0f141a2bea878c5311ccd38ae5018ab9144a078c7594e67961e2c346988e669c5338a45298e2aa1df370c75d8b6f2012345c6a98d5d0b1e078475c8dd31a122d3c5a98d76a1db282c71b50eb8ba64392874c40721cf) (ReplayFast.packedGroup 6 0x10dc8a68f8f009a3c2250bcac316fe14a40758cfb142e3c22760d15f164629e46ae8d1719d22dbc53190af1d8246bc07b8bcf190a2e1431590e29a4335748af8d1d175a0ebc68b8b6f21ea271c6908d9712b644fc5e08bcd176a46bc8db90a91e16163c4fb8c2f03c23ae469491b3160e46d28dbd15f1aba345c5b786cf23624452690cd5d1a4233ac8af8d1716de1b3c87a89c7236e2cf46ae8a791aa6163c0f0915f1a2e2dbc5918ac7216241bc58391ab160e2b1c5688eb922be357468b8b6f0d9e34745d683af186237ec006869913ae3d9c7b58e0519322e7470b91b9234e356429d9125141a29948d4512598d22b4475c8dd322be357468e8bad075e340468b8b6f121e43d44e390a11d6e3e4488f8cfb224a3c2c602804d1fc63e3c63584371c9946e67b48cd31d72457c6ae8d1d175a0ebc68b8b6f0d9e40e469491b9141a299446c8e36a373457c2418ad1167a357468b8b6f121e34745d683af21ea428475b8f91237243d456890a11d6e3e448af8d5d1a3a2eb41d78d011a2e2dbc4e3837b038e33ec6e68529224a408478551b99c1631848cf51ab96d22b8c64483d1230a3f5460c8b79235637ea8dbcb992142283453288d91c6d46d666b8dfaa367457c6ae8d1d175a0ebc6808d1716de243c5918a7919d22c4c5868def16d22b8c5c28c89190a2ddc73d8c69111634f41f48cfaa363236485051afa2be357468b8b6f12fe298c8578fb4a35b3ae468090f5138e2dfc04085ff10aa2ebc67d8cbd1a5146ae6518fcca3531e3471751a7958e2cf45878b11161a0c9474f87990e5e46961e88df2a33f3ae46808131064a33ec6ac8529052e3932760d15f1aba345c5b7897f215e3eca882cf911d6d2b8e3158a8913762b8a81ccb13161a30246218e7aa1632b448af8c6f1aba345c5b7897f164629e46748c8321ea42c453190af1f223ecc75b80f72142321481c8b849a43457c6ae8d1716de1b3c7c98eb721422e4450688d915f52b8e5f88eec9baf2ddc68a515f9aba345c5b7915f1bae44fc68e8bad075e33045718dd71a4231a4818915f1aba345c5b7821114f237b459186b703e62da48bf8d0f1f252b8e6948eb903c2163c6a98db89baf348481887b3167a457c5188d5d1a2e2dbc4bf8d1d175a0ebc5918a7919d22dfc5908b1d142644fc6eb8b0915c638246448a9121d6321423b91a3220a3ae40f0858f1aa633ac7c98f0905c21e7c5b491a11d8238340068daf19a63dc45ba919f1c15468e56287b3193a44047504dd79aba345c5b7915f227e40c43678d1d175a0ebc5bf8dd718d2457c8188d5d1a3a2eb41d78d011a2e2dbc10886cf14f243d44e38b230d6e07cc1d18b6922fe3e4c6758d530b1e078467d919b1e162ed45f58e509baf34a475c81e10b1e42a46a99115233633ac0dc90571f264394784519ba142091488a517f96fe3c245da917ea343298c8894d21a0621ecc8af8d5d1982348475c81e10b1e354c6dc8a791aba40c48af87b31a423ae40f0858f1aa633ac7c98a131462345c5b7897f164633a46608ce5173e2dfc8d08b0915c6466c7048d9d1912298c54890eb0ba6321476d847717822f347848e751ffe12546678cf51bad468681887b322be288450f8d5d1a2e2dbc3678a131a423ae40f0858f2152428488a81b91db62eec1018a650a9e3a2a690cd1716de44fc5098d1d175a0ebc5898b0d220a3484694519f8f9637828c8cdef16d13b06634915f2062357468e8bad075e345c5b7821114f22e7c5bf8b2320de367467581e11f263ae469486b703e62da47848beb176a39426d9ceb91b66354a690ce6f1a4233ca8b0d161199d467644e8b3b187e345289fca13227d44568508a6521d942de6448b3b216d43b687690a0a2bf40c48af91151aba29e45bf904b19d6354c2c781e11d7234745d683af1a02345c5b780c7164633a4584873d158a2cf48ce8a791aba37b45bf904b1a1e1cf45848ceb1aa6163c0f08d1716de25fc0998b2319d2347487a89c715722adc531911316d238ac2bb8ec11c123b2c23b91911ce94676837919b18d22b8c7048c89152232143f18fa5001a36bc7b38cd316ea3a6464e8e0b127a147c638865f231335648c48d2895c72cf4562873d1612357468e8b2315722adc5888b0d1d823b0c6d78f6719a63dac74c8caf1d563e643978b56a3372cf4562873d16122c8c53c8d5d1a2e33a48cd873d1612357468e8ab9156e3b045718daf19a63dac24a8e991d56466473a519b9c1232245488c8508ee1f8c73a8cb51f4938ae59e8b0919a6382c63881c71c5546660e88f98a32f32447d251959bc2382a8c8d19105c22eba8c9d18504b946466348eb91aba34745d683af1a02345c5b7828312fe2c8c53c8ce914c6450c5f191131bfe2da464286b7090a2e146948cfb154e2ee48c7c9051af146366538e6f16f2081c8c5cd031be1307e5848ac318721d7459e916b183e32728c4ccfb03a645be4828e40a2fb2d7473a4a17861a2b9288ad15f158630e48188b11161a2c2439e875d167a45ac3cc8c1f983e45ee7a3825ca2ef325c73750dd9aba345c5b781331982192c6868be714c23ebc0be90dd0405459e39e8b090f3e45ce1868c94a2bf40c48af90f5138e2dfc8b9916722be45dc5688c39189635746a9858f03c23ae468e8bad075e340468b8b6f0d9e2b1c3ae8b3d0f6645ac8618c1f04ba)))) (q (q (q (ReplayFast.packedGroup 6 0x29e46ae8d171a4246945b491af19823b040f0858f1aa636e28d2d1a5235a2c148d78d211bda30c46fd86991932343c8af8d5d1a2e2dbc68e8bad075e2dfc6608f932096256c89f90e51e1237bc6948eb903c2163c6a98db8a35b34846f68d0f235e34848af8b2314f2357468b8ce916de2dfc660904b1b7241bc85791aca35f469469091ae93f327e43cc4da9801a3d9c5828ad1158a31d46d451af9bda343c5688b7f191e34947c98cc1235e07842c78d531b714696690915f1aba345c5b786cf1a3a2eb41d78a791bda2dfc6608b231b72343c6a98f930b1e3adc0f08eb9234a357453c8cc11a4236e46a9858f03c23ae46f68d0f1f263adc8508b3d22be34745d683af1a2e2dbc5bf8c8f164628c45688ac71a4a42cc4fb8b07236635746608d211b72354c6f68d0f1f263adc8508b7f191e2b4469290b313ee2c1c563858f03c23ae459e915f1a3a2eb41d78d011a2e2dbc4878c311bf6003434c8f6719a63dac7028c991b92385c88f91a7236a35646948297233e39347058e6919f946ce5b48ae3236632246358483230a464a8d2d04b234a3b044ad913f21ca43b44fb8b691a523c2452e8e0d19ae37ba8c9cfd516ee34a2859d15f1aba345c5b78a6b216542562fd9094a1bb2e648504ec19aba345c5918a7916de457c5718c891d7234745d683af1a02243c6748b7f1f26412c6cb895b227e2ed47608d291e1217fc65e8cfaa35b243c4ad91511c7146968af90af1aba345c5b78b7f1d6e330c850895b21b144c668091311d71460e8af8b9f16fe163c6ce8d53215e33ac8c1895b2095460e6ae8d1716de2e7c5bf858f1b3a354c8548ceb2142436482551bd9ab234da557cca31c1940865ce9020a36b2b1c5898b0d124646142338cf29cd32dfc49585291cd23c225b9c9bb11c22dca760cd3d1c7632144dd8b849a43457c6378d5d1a2e2dbc0998d1d175a0ebc5918a791982348476091b5143e28845188d97227e2f045e68bb5155e31841f491bd1aba34748d29182a37b2da45718c89167646f45628db51a523ae469b81e11a62163c6a991ad21b946f66ae8d1d175a0ebc6808d1716de04cc5cf8cc11b3a41bc8de81e118e233ec2989192955f46d48af8d5d1a2e2dbc6cb8bcd17a2256c5108a1f1d823484584835b121e34745d683af164629e46748aaf236a457c6ae8d1716de365c5da8bcd178244fc5188ec11a422c246378d1d15722adc8c18c311bf6351c00686991eb6350c6d78f6719a63dcc77c91ab1df92abe5b48ae3170a32246428c3b1676238469e8e3918d217fc3ad8aaf1cb631c45e58d61237a37ec60a8ac51e8d2f2e584841105b22f2c70591bb1a6d36d65bb8db50bf63d9c7e951bd9aba34745d683af1a022e7c6ce906f03c2437467d51bb8afe3562892cb3b237330fc7f451839aba345c5b781331a3a2eb41d78b9f16fe33046ce906f03c233ac75c8f931a523c246218def186e0484233810319ea3de472f8e550f9646b663891939a1a298469351b59d8235748af8d2118de34745d683af1a02345c5b7835b14f237b45918ce916fe46d48258ceb1aa641bc2c781e123260fa467d8d3119e246945b48ae317d22e146448c8511c20b145f991ad1d05464e6ae8a7916fe46d48258ceb1aa6163c0f08eb91d8241bc8af8d21161234745d683af1646345c6748b6f232635747608b7f236a412c675906f22be34845848c6f1a3a2ae455b8c311bf6351c00686991eb6350c6d78f6719a63dcc77c91ab1df9464e5b48ae3170a32246428b3b232631ac2418d2916ee34547ea81031ac2460c84a51a596122ae455b8c311bf6351c00686991eb6350c6d78f6719a63dcc77c91ab1df9464e8af8d5d16fe412c6758d530b1e078468b8b6f121e34745d683af235a34f28d5cb0916422cf4562863f16ea32747558e0b1d320dec0e3893d17fe445e7ce8def222d46d66ae915f18ea34845848b2314f2345c5b78ac3236a46ac630919315862b445848c311bf600347b391a4a3272da45718c8907a2464c64e51aba36a34845618d5d22be2c2468b8b6f14f22c8c8d591b51a422b0c5688c75161230c46fd800d1ece36a28d5cb6915c6322459d91b318d646ac8c28fd50d3230646fd51b3a2be2c8c53c8d5d1a2e33a45b78ae3170a32144708ad1121e34745d683af21ea2dfc69e8e39010221542fb8b911f2233ac7848d53180a38342c7869903c2326475c91b31a5136a631f91a5993a36a48d251ab98d618ac7f18c8916f22cec7f450b19aea333a734cdef1a51372663584831fc6302469451b595a23b046908d5d22be34745d683af1a02345c5b78a7916fe323c5cf8b231b3a41bc0f08ceb1f2634945128a27235e0fa44e9852319f64374638837b16d22fcc7ef50dd8c7e2cf46758f9316122dfc5878b0d1c160b644418c9f1a5a2dd472e879521ba3c228d7cd5d1a3a2eb41d7915f1d7246bc68b8b6f121e2c8c53c8ce9236a18fc75c8dd315862c248af8d5d1a3a2eb41d78d011a2e2dbc4878b2314f233a488f90391a52285c7268c6d086e0a5c7c78d591cd237228dacb6915c62e1464288e10bee38e28d7cac318d6120c64e8d2904ba302473f4dc99a7a3212734c8631cd21cbc0418e051b9140e66048923235e40e28dbcd151f9946be73f8466a23f3ae46e9915f1aba34745d683af1a02345c5b7890f16fe31a488f8e4d19f6) (ReplayFast.packedGroup 6 0x46948af8635075e340480f86cf21ea2dfc3d990a7167a457c55a8a63234a37b4811897f0d9e43d44e38b7f15722adc5868a1d21e6217c5548b9921423eac5d78ac517c233c43e58b750d3e277c6558de51e6d429e7c88eb71986284c88a919918ff2c546848c7ea3332b145848b3d0f66428c8d1825d0e32327c79f8cf91d3246647554d2b89ae07143fb8d2aa14b2a2483e50b98746368a8d2ca792349285e3258c949c0330140638ac715ae457c5888b0d0eba0bdc7f18fc9194e1b147b38c690f3e07cc18d8ea1195e45447f98df3120a21f46b68e3f206608744568c7b1a09398e3cf8e6296f31eb47be8e4ea34b2c8c6e18ebb19de2b4456b915f156a2dfc64791a51a2e2de46af8e01161218fc50b90ab1fe642e44e983e90a7645446b690a52296429c893900921763e4c69290fd1e1204a42498f4d01d63c94788860b1c26416463150b99b863aec8d28b791a2e357c7008b2319de28c48af8ab5217218fc5848b3d15a22b5c8af8dc31d762dfc6478cc1180a45a463583d112463fcc5c884d7201242b485d8c8119d62a245fc8d251e32124c8c18db8a17342e480490ad217645128a5cded15a22dfc6478cc11b72343c8b8d1331a49429631f8b09167a2b1c602830d22d22e5c1e881b11be633e4860c72f1d55451667590c1228942e656b915f21563fcc6af8ad1156a43d45bf8211217233ac8998f911e122f8c5dc80eb1ca142ae604892322d142e64bf8ad122be2ad45bf8c8f1982349487e91331b71285e56b915f18d6120c8b48c091fe543065bf8f931e122b1c5188ad722be430407589231fe52e4656b915f180a45a44918ff30c7e2c245688a310c6a0ebc68090f5121e2e444bf915f0c7e2c2459e8cc12266460c6dc4b9197223e446758d530b1e078475c8dd31a1240ac6348a16a2d32b1c8b48c9ca3072b1c61c9183198138068af8a31226a2ad485088d9141a2c8c6e18ebb19de2b445bf8c8f1c0229ac3678e369c03402485690bb19d6349485c8e0096f32cf4563915f146244d45688ad7156a307c8b5875d0f6642845bc8c0521461c646558d150d8a37cc750887d1ada03ec8558d09221a4292853ca631bda2b4456b915f21ea2dfc4bf90fd19d644cc8538f910b1e3c240f08be31d723ffc6e98ba51a1228ac51690df19e214c43258c271ac9454631a83af1a022e7c67d902520c545265448a9aa1fb2dfc6478f931a4a2aa47844e679316399a8d2d15f15a22ad45bf8c8f19822c8c5b78c8721ae25fc6758d25234a43f480a90c71b7143f65638c6122be2c8c6438ad116fe323c86b8ceb1a4a3e4c5b7821116222c3487e914922a2357a8d2cb23190e457c86b8ceb16de2ad45888b0d234a45c45619015229646348b98c0516ae39fc5b4825d15c627e28d2d15f1646321c5688b7f191e435c6758d251f262dbc1088b11161a469456191491abe0bdc8a850fd95a22dfc6478b23190e457c86b8ceb1a4a2dbc5189135148e42828b9cac318de28c456b915f156a43048a2518d96de2b5c59183d1124632247f98a8923192d5e6028b6f1646457c56b8b11161a39fc12e84670f3237bc52f8b411fe632248c6cbf920f9452e5618ad116fe323c5918c8722be435c6758d2516de243c56b8671093635b483182971c72394c2418c690bfe40e67f9903916d14056674832f0a5a40528b8cad116fe323c5918c8722be435c6758d2516de28c489a8a47214145463ae915116d245c4784914b17ca2b0c4bf821115ae457c544802317e23bb47db840714863fcc6048ca718d2371a8a5cc89195e365412e8b791cfd45c65918c8716de08448af90d719d63e4c5688b7f191e349456182f70eba45445b48ad716222c346028ca71cfe07cc12e8ff3195e1e645fa8c8914be008c8b851518eba0bdc5618ad722be2dfc59191511e122f8c8a59039194e39bc7f98c1716f22f0444e918d1ca236545ab88630fe634128a5cc692295454660282e1194d45265b7897f1646321c8af90d719822c2431f8b3d1b722b0c5688b7f191e33ac6928c3922be33048c191489d83299c5f08dfea37b330418687cb20c634345338be10c323ec28c1ca6310be3eac5f08d0d235f30343e58b9b172d46965688b7f191e2c8c643915f21ae33ac6928b6f0d9e28c489a90a114d62922690c75d158e329a8afd15f1aba37b469091a518c223643e983e90a7646bc8c191bd1a4237b475b8d0f1f2546f68508d0f158a2c1c68e8bad075e345c5b78b7f1f26412c81190e51e1238340068daf16ea3a64186893d2379460e6908ded1a1e457c69091a518c235748c18ac51d8242bc58491af167a148c1f487d31a2e2dbc4878d1d175a0ebc5918a7919d22dfc7c9904b1b2e44fc872915117a23c24724907d18d232246da8d2922e634da8c1d1af22be46943e988d91aba345c5b790f5138e42848c18eb7173242a40f08f9321ca27dc87e8f0aa35f35748af8b3d1a2e2dbc53c8b23158e46bc5838a4b1b5237ec60b8c1918622da45718c8907a246da525cd2122be469446c8ded21423adc6878f92a35f34846f68d0f22be34848d28c611aba2b1c46c91af1d6e428476090af16122b441f48c6f1a3a2eb41d78d0114f22dfc6478cc11a4a36e46a98a4b0b1e31a40f08eb919f6285c5728d29061a248c8264ec1998241bc6dc51af9a4237b46878f92a34b34846f68d0f1646)) (q (ReplayFast.packedGroup 6 0x2c4c5868a631bce0bbc2498f571f0e3c5c5e88bc1177a2ed48d88ff31e1232045bb888b20c2326c73d4dbf92b62c8c6e18ebb19de43bc6758f932176402426b8cc11b7e2b744ad8a1322be2dfc5898b0d09263d347ab8f170c162f445e08bbd176a38e471d8ff31e1231b415e8c691a0a0c248d88ba91902180c5bb8c991cf536fe6dc8de79426298c7da8fb3179e2f3407b8de71dba35ac8d8ca891de543b68d890ec96f72e7c8d28b7f209637b46874b9f92fe43cc5918dc31d7633bc8d2915f156a33046728b7f14c62e7c5118d97227e2dec5e08bcd176a3ed46ff8fff22a614b480b8ceb1f26408c7848add186e34247f98dd31bde048475c846703c233d42c78e730f86333a5cfd15f050625fc8798b231b863aec67791a50c6a43d44e38b9f16fe2c3c588904b173233ac6df8add14e2318446c87d30a7642846b68b09127a274c5628e9922221a7c4ef8daf14ea40946528cab1d723a7c74e8c9d1ba62d7c1688ecb1f1e17ec7f988dd1c2529c68af8b7f234a412c6758b231b863aec67790f312fe36fc6f68add21ea271c5cc8ab514c6243c09986cf161e2c3466690a1161229c487a89c7234a2e64367915f156a298c666863f214129c659e911114e629c48158e3918d21f6480c8e2b10da40bc8c39150a05f43d44e38b7f125614a45d78def1fe537a65ba8de91c152a766888c11170133365068e36945728ac8884dbf96fe46948258ceb1986457c55a8635075e340487a901f1f2236fc86350f39646370c75d8cef21e643bc6608db91646370c75d8cef21e62dbc68b8d5f234a43bc675902315ba2dfc8258a132012135c666915f153a2c240dc89d31c1235dc64084772346147c7f98bbd17f2379c0368503205d2a768af8ab521e62dbc68b8d5f16fe46945918dc31d7633bc8778ceb2096408c54e8a6315ba284c7c98eb7199a3184850919b01f645446b681130372274c65491831442287c5da8ee31d163e1487d51839e121e7c73a85771a3e418444f812f1bb21eb48c150579e9a3b7a654cceb1f262dfc6608bd517c22f8c6868ca91e11291e86f8baea227437c67850f3a1e633345918dc31d7633bc8af911319d644dc6af8a471446284c888905718fe466282bcb231b863aec677915f148e44fc50e86cf234a18d41d790f516fe3e4475b90a1233606e487290572199444e8af8ab514c625fc09986cf199a31848d28b7f164640347c9904b20463adc89f8add215a3fcc68491132142466c07d91511ada368c6af8d17220633a45d891a120c22da46a682e6a1e745048795057a0ae44248854a4799d6457c55a8a63050625fc09991a521ea271c5bf8b99148e4284584912715ba37b485b512799d6457c8d28635075e340480f9199162a449a523d1a519d6457c55a8a6312fe1b3c5f68a0d048a45445238add1bda148c8c68fab1aa6163c0f08eb91ba634245158a2d1d16153c2a19172948f43d44e391a517322dfc661915f156a291c7c8517384062f0c772518da1ea271c5bf8bd517c22f8c6788baf19532c0c7334d4d993237ba6d1cadd22be44fc7f9813316fe0e8c0898da318d643947848e751a9a418281bc5d314262f3c5e690371dbd2e465f18faaa14f147c76750ad95ba42b2767c2f715ba2c8c5898b11161a33cc6d1886d1a8611dc7b38caf1d9d33365918dc31d7633bc8d2915f156a2dfc6608ccd214e2e448a04ccd96de43bc68b8ceb1abe412c8118db91646370c75d8cef15ba284c8778ceb1f263adc80484d722be2a748768b090e7a2cf47048d77190211dc2e98a892346147c7f98bbd17f23b7c6f38ccd00da140c011902f1b3624148a8848506f639d46548e0aa28b1c8c5de8f16953b298c56e8a131646370c75d8cef21de33ac7c984d716fe330433386bf134e3d3454e8f09167a1ecc8c18be11a1a2c0c509915f19822f545e68be517c23c5c6cd8d0d0ba61c8c17081c719023fcc5bb9066a3072b745098dc31d76402426b8b2319de457c7da8dff1a9e35ac23b85d300463c5c6cd8bbd05c23fcc28f8da2a28337b456e915f2282343c856d00d221d45066dc8cc09723429c56e8b231b863aec677915f1722444c89b8d5f22822c248af8ab514c637b456e828312fe04cc8d290f5138e2dfc85b904a9723457c55a8a63234a429c56e8cdb0d9e42845068e36a283288c88750b7a16e2b1456e915f22ce45448a08d091ba63ae40f0858f1aa542de5d78be31ffe2e946a9858f03c23ae46e98d09145628b48a090df22a233c43258c272255450654c8a9514e229d439e8b091bda2b748af8e091902321423b91a30a3e3fcc4828e1318d2111c73a90171c5615da731cb0f161a398a86bcc8721ad444e8af8ab514c62b744bf8133234a2dfc5918ceb201a3e4c8258a13227e3fcc8898add22be44fc7f98a1319d63e4c5318b7f16262c34562851f2146029c6a18cf318d207cc8a08f08a227357c68b8ce922262da485b85d321d63b6c7848bc1024237bc8de8c37172142de68b8b2312fe33a48898b6919d63e4c5bf8cc1170a32147608dff1a1a2f545e68be31db63c246358121216d2e4672f8cf508cd4166515910e99b743d44e38b992152288c66d50fd96fe3e4c8258eb72229429e8d2915f204637b467591371abe429c68750eda14229ac8765127a2be34246e98eb903c2163c6a950f3a34a37b46879022a14f) (ReplayFast.packedGroup 6 0x43f400686991ece379477e50fda1da45a487e91a5160a43d45bf8b6321da457c8b490231bda2dfc87a90fd234a28945138d0f1c0246948768b051c1938068668e0121be32ba5b1cf911986256c8728e0d219932be8a88d3119e1325e31f90ec9bbb18646ee5177a34a43b4582917722be452c5bf8c8f198233ac7c98d251e1228945138c9721be343264bd1a5160a30b46cc518596222c341e88b410f3145de70691a4a2d343b456191a5160a2c2c6d48b3d0c7e3e946fd8c15182e3d1c8b482d907a23aac5b08df2a1b7371c5ee834b21b63942700c92b229943f6876915f21fa408c67591371abe46668af8635075e340480f902319d6466458a8d091ba63ae40f0858f1aa543f6876915f21fa33ac89b8d5f234a43d48af91331f222b0c5188211160a2dfc5888b0d05ee1d747009177230a325c7508f0918d209742248caf1be62d8c5ae8fa50d32275c7f18f5d1bf2305c5e08c111f8e39446288bdd174943f6518915f16fe323c69290d51ba63ae40f0858f21f940e663490ed15862b5c8af8b2307b21da481c50fda2be44cc09991a521da2c146608ce5229636a46fd8c2d184a34346ba8ccea1932dfc6608d31061a34348648f0899b7027436f81251c79427e5f487071f6143b68af90cb21da427c46c90a0a1973adc89a90cb1f26288c8888ceaa13f457c84f8add15a2336c85090ed1646370c75d8cef234a2dfc50690fd0d9e269c7a984d721de33ac7c9904b12b6451478b8ff317a22f045da8f09185e3dfc2338d61188943f68af909f21fa42b456e8ad11bda343c8af8cdb2142299466650fda13e2b446608ceb21fa36e27bfcdef212a366c64089bb236131165838dfaa20b2eec27e8ee197663b8284fd15f219643b45918dc31d7633bc5bf8c8f213e457c86590a1141a2c8c6e18ebb19de44148af90cb188a4282882d023220a37b4687509f89ae2dbc8778d1719d6408c69290a1141a46948af8cc1161e2c345838b3d213e1afc7a58f7f22a204c47868d0d14d244a470582d91106358479e8d2d1c1a300c70f5115a22a3972786cb07185a14c47148dfa9eff3d4c04780571efe3df44d38f0d0cce3cac5138ac715ae33ac7c98a0d18de457c84c80571efa269c56b915f16fe30246028ff322a63c2284cd09918d60f444918c811fe62a244828529097a38fc726811714ed42666758f93234a2dfc6608fe30d3237ec7068c2d1e12426488d8d0ca13f457c57d914aa07718d41d7903a997b04c42988e0a988b2834367915f2296299471b5105a2be432c85090f516fe408c67590ef0d9e441457d9046a2533304638853106f634348948d9aa0b32b5c82c50eda2be43b46228add15a2336c65e90a0988b31146af8d1716de427c8764c459646370c75d8cef188a43bc675907d2045311684f90eda1da2c8c6e18ebb19de31148d390ec988b2dbc68b8c451abd43b68af90cb21422dfc6478cc121da357c68b913716de33ac3678f93204634948308d0d1a2e2dbc68e9156997b31845688add234a457c5bf8b23141a06e412280fb22a235b465e8add1646370c75d8cef234a2c3c58881132182044c5688add234a457c85c8ceb160e375c702917ea1832c1c59e8dd71bf63e9460c8aeb0fc63a746bb8ca51fb132f66af8d17226e2dbc6758b07167a3e4c825913f21ca3fcc7848e0d197a003434c8cd321823c127ecc4391fb1381651191109baf2cf4591800d0d32358466984951d563a8439784391e0945fe8af8ceb193628ac6f68ad1234a43d44e38b7f1bf638346168baf19e2437c68750b9a2be2dfc806904b18fe44fc85c8ff2988b457c56e8ad119b642845bf90ef19d6412c5058f9309ae2c4c5868c45134e015c5bd91451efa3fcc8bf8cf3020632643628e6f1cee22ec23b8dd71aed311656890ef19d6330487e8db8a2ff31a435b81f322fe366a8d3d15f15ba2b4466d90a1141a1b3c8d390ad188a38da8d3cad10d9e330467590fd1b7131166f68a651a1d38a66c28e0a993728b4888509f98c2457c86590a1234a18d41d78d0121ea2dfc647909f0d9e457c86590a11936408c8af90cb214228346f6915d1a1d427e7c88d2519d644dc6af907d203e330c5058c7f0372091487291511e1230bc3cf8d54993728348af86cf22ba452a8abd1a5185a1b3c8af8b07167a455c6fd800d19a6382c64d91a5160e1b3c8af8b7f213e3c247148e0d188a11bc0068d6d1ece38148d34c9b8a624542830ca691491455e8af832522ad43b65918dc31d7643b467751579ada11bc71450eda0fa408c67590ef20fa37b481186cf1a1e457c86590a121ea2dfc8828cc31f22283457d507da34a2c1c851cac70eba461412e90a2a2a7289c512890517721da478a909d0405432e87a8eb7219644d288acd1f0019441687a8a1d220a4452873cb6f21ce32225cfc2e11b352dee8af8c6b0a3e3c5c5de8ff29b7f0b6470550f3962a2c5c75051a594f246948af8ab51b863aec5bf8cc1164633bc8798dbf121e25fc36790f31646370c75d8cef234a457c55a90f516fe2dec5118a1d1b2e256c6f68bd1179a2ed45cf915322223ed47db90231f22433452a8a5d14ce3adc83e8cf121da455c61987cb156644ac71c83e922a12e7e5cf8db9198136fe26b900921de42ec675904b2046256c56e8dbf18c20fa48a88db9142633ac7c98b231b863aec677915f16fe))) (q (q (ReplayFast.packedGroup 6 0x33ac6a9858f03c23ae45638d1d175a0ebc6808d1716de0a0c3a18c9721ea271c5918ab9167a2c1c6fd800d0d32334c7f18dc90b360f444918e0b1d5637cc6448d2918e61cbc5448ae317f235648738b690a7638f4710880306f61cb46b18cfb177e22b45b251af992e2dfc6478f931a4a3adc29090a09aab44dc64b8ab9156e1d8421e91331abe2ad43cf8c2f1c1a35546518b151d8546ae5068245199544e66ac917b8f1a389a806cb6f026631c41bd8fb117d22da26c0c53113163592897c97719f5390648285291c81457e3c490ed950e3f7a8d2c2dd1db5325e53c8c971bda2b448d290ed1646370c75d8cef22be43d44e38b7f225e43bc8568a2b193638146c08baf201a2dfc8af8c97225e381456890f5138e36045d78dc31d762c8c67790ef121e45ec1f4892b22724442806d1511a6233c486f8d0e9b0343b4562915f1b0246948068c97234a43b46c091ab234a43b46c08ac5167a2c1458591aea3572cf48bd8c6f15a22c145908b1d18b6383400686991b5e3d9c6698f691ee23dcc64c8ef91c1646ac6f0500d99624542897cb7f192e2b44675904b1f2645ec51990ed234a457c660895b142644bc8768ac522f62dfc64b8ad119d6412c4ad8add22be40346848f931b0246945828cc11b2e44fc8728bc11e1230bc8c88d0d17622dfc64b8ad119d6412c8bd8d97198236e45e6813314c21864693512f967a44bc26b90ed158a2dfc64b8ad119d6412c509895b1442287c6c08add234a2c145918dc31d7633bc8af8cc1185e31146dc800d0d3236bc64c8e9916ea24f43e5830d207634348a8853b14c218648828203115a05f48b48fc31fe604bc7aa8c071e2e2f447bf512f9e122ed478b812f0e0a1b4c6dc912f12b6284c5da8f170e0a0c7c6c091a521da2c1449591991ca231c45ea8e2918892ec65d89150a3232c848c8512fa2a234c46868a6117ce44bc6ba8faf1d3626dc0be8fbaa2f7325c8768b231b863aec677915f22f644dc87790ad1456326c6af9141158a2cf48bf91a5192e43b45828e09167a360456e8b2316422c74706800d0d3235846d78cd31ee23c1424a8b751c1611dc3e58d711ce945fe7028c971bda2b448d290ed160a2c2c87a89c716fe2ebc8bf90df001a33c46068b7aa2f7360464b8ad1234a43b45828b231b863aec677915f16fe33046758f932096284c8bd91511702457c8bd9151192e2b74675900d1a122dfc568904b1f2636048d290ed160a44fc7f98ac517623c2487590e51b6a31ac6af83a31d9d2e0626b8b6f1a2e357c6988d0d158a2cf470491671b7235dc6408f0914c21f8c2e98bb517ce3e9478b800d025e334c6eb4b7b9eea293c7fd4dd79f6231c47054bb1861a2ec464a517b96fe325c5688ceb2096360456e91a521da2c145918dc31d7633bc8af8a1322f62dbc68b8d5f167a38246bb87e308ee3e948d18dd7001a358428f8b7b2076334c24a8ff3063e382c73a890518e231a40e98e40a2f72dfc64b8ad119d6412c5108a1f1f2636048d290ed160a2c2c660917b192e2b748af8b7f15a233ac825913f1fe636048d290ed160a33045908c2f180e2e046dc8ac514c246446864b81992e2b748af8b7f15a233ac825913f1fe6301c509900d21da2e046af8c7f03e63b3a8bdcf0921ca31ac6dc8ac521be343459e90c3181a45ea6dacb231a2e322459e8db4a3231f2c649900f172d2e068768ac5234a30bc5bf8c9715a233ac8258b051982345c59e8b811bf6343434c8c99232146664958e10a2d3284c4828529228a0c7c71a4d678f963e526c0c63f21d940d65439034970346946178c9721da2c145858c0d0f962e6c74a8ae715d62e046c08d66a323325c56e915f16462dbc099913f213e46447f94c97a1da2c8c6e18ebb19de46948af90f516fe325c8b490231bda33ac89b90ef2332357c3e983e922a234c4678917722be325c8b4902319d644dc8cc8d5f07d24544876830d16c636bc5ba4b63801a43b48d28b051c1945de86690e519863e445128a2721be343a8ccd169233243b28b4cc971646370c75d8cef22be2dfc647916907d245448bb90ef19d62d8c7c98d251e12289451390daa2ef457c64b916907d245446f690ed158631848d290f516fe323c6988cb1229636a48bb913320b2443c7c88d2522263c228b4d0ed22d243b48af90d519d644dc60f8d5ea1ab43b4518915f16fe323c7c98d2521aa374c75c81e10b1e42c487691a5160a2dfc60f8da91abe383468b8f09207245328b4cb6f1a2e307c6af510f95ae28b488750b1a2be45448998133234a33046988d0d1b524694582915f198233946fd914b184a42c2658cb051c1a0c346584c979646370c75d8cef16fe323c64b90ef19d63e4c8118d25144a289c8b48b631e12436c5bf8b231b863aec67790ef19d63e4c5b18f0922be454487691a51b5224ac5918dc31d7633bc87784d7234a43b45828cc1188a37946168d9b1a1a1c1c88d8f891c21436e8768b231b863aec67790ef234a33046988d0d1b52370c75d900922be2b5c6848dd31d7207842c78b2319de135c8d290ed160a33046728c451bca30946cd8ccf0102436c4718f4b1aea452a7c4cf890b7d2d8e8d28c2f21da36a46224de5a34a30c46fd50fd927638b28b4cc971646370c75d8cef21de33ac8118b6f1a2e357c60f90ec992f325c8b490ed15722adc5868ac5167a) (ReplayFast.packedGroup 6 0x3e166cd8bf51902372420391b097f32fe48d85183958a0bdc74c50e5958a43927ffc84d1ffd2bf6426909c9eeb2b145828b0b196a3dd457e800d03623a645758ba0996b2d040228d770fc611dc65a8ba0a0e32f648384ca9931e3bfa748cd331d21466e5f28dff1f6a008c6b5518797b6461a87ec5f721f9461e4058fae9ebb29ac5088bbb07aa3d7265accb51d413d767ae8ed2a05b2f64816502f93be2dd27bdca631ef538ae65f8b8ea057101c82d4b5f91b212e471b51698f66382a76acc531f55415e82b8faa9ef72f845dd8a6f14222f0c4938f7f1ef63eac77189290ec63b9c76a89811e9645a2648c5b3192129c633e8e549a0b2edc7694ccd961638340068d61199a2dea8a5ccd32295333624a839b1d4145fe8bf8dd31d72322c6648b95199a40fa7a6ca871dc942e60a78efea147298c8514c91960a30946488b96a18329845f0885f1f553b865968e1ca2b729948ad8ee120bd455e6678ce4a353299407d91a89f7740fc5ca4f7b9bb23df47bd89e917ce3eea648cc911b6d2d9681f8b949dd73bac31591b097672edc5088bb29eff0bbc7c38d751efd45a65f18a671f5d3dfe5db8bc313da0bbc2498f871efe2d948b44ee19776284c7708e37134e3c543b18f169dc32eec50981b913a63b827ddcd751f754186197852d1ad5393621b88dd1c9935ee75c8d291a0235ec67d51a791b238ba6eec4fd14222a1c6ee4a5b82520bbc7f68a5aa0fb28440078bbf1e2945ee53280fb22f540863cf9020a2a710f48ad509994ca217c795c43d1f5544a65f08a6510be10f47d58d8b22b533366a48d54976713f45d94fc79a9235527aec6cf14263b6c40b8e36999728341228cca96bb30bc6cc4caf8b362e5a700c43d15f529263f68f891c6e292450590469b0b36147554f898ec21b94823514d97b6453288dc17d0c323f0a6f2c439237134866028d209b0b36147d3514d91e2374281cc229053a417a858c43d07aa417a6c7cded1b1d44e65328c6109a244e286ac0e300fa411a889c6b718793ffe7c88927198542263b490889d37394448c8e9aa05b0e0c8168ffea1b72b3c73c5021958e1d7460290211f9545fe31a83af1a0245dc6848adf15c22e5481f917f1a0e163a5b1cd070b1d40fe81f89f3198d45de8038ceb1aa6341c2c7517f991e45fc5118a1d1aa634246758add1a4931fe5308fb0a13f298484f4ecf9f5a3d5c7f0517fa2fe34245148d53170333ac805517f95ae33b48254e29a28241cc56d8ad91c51450656a8ad31c5340fc5ca4ec596823b12805d00b191d466659e8f7494132994504810b0a423a2a8adca651412456a7bfca8b151e3c725eecbdd06963a6a8b4cfeb1e3944165b78d16976329845f3904ea3233e5c1698d86a1cb126c616864b19252d9653f8fb09f77394474d89191f7538865ee84f91d353f8e5638c0912463f8a849c84d09f22f8c8498faa9c7b04cc7d84ec3801a36da6e4cc810046366a879c49b172d46ae6a48aaf955e3c1a662ca1d1a923312899cbbf22653f9e5e38fe69d8f2d0c5a48ec6997b2cf465e4d359a6a44d26aacc8f155f34d46704cc5998a360a899c3511e29452e59e83251c1537ce2a78e8aa0f305b46a750a397b23ffa86ece7505ae39da6bccb6f05061a346998d631af22fd46a88b4d16d13ba65458a8f1dd143d60b68c84a26b33845c4516b9f5640b63568faca07f40fc6634dc59a9237146ef8c8f197e33946704ddfa07e377a813ccc5204d404e80989c71452288c81651af9aba345c53c8b23161e2c344bb900d1cb928f664b8a3d235e33ac8b58a31226a28f48d78ceb192e43d486e8ceb192e2134071906f214640c286ecf911d6e428445c85992062428c8375135a26a44dc85088b90b32357c8518ab4a2d7325c87a8b7f22d6325c87a89c7143a148486e516b9f223adc6618dc38bfa42828b7c76922dd28f664b90f516fe323c51e90cb2142370c51e90cb22d642826e1cdc3192e2dfc21e8761156a357c68b90f716de374c3678eb903c2163c6a98ceb1f26408c7848c05185e41e26e1cf911a4a3c2467591371abe0c8425c86e5156a330c6178c05158e33ac5918dc31d7629e467790ef0d9e283459e8b071bf6003434c8cd31fc6166c1e88eab1be61cbc8a5903b14ca1e347135033801e40ca83ccac7192e10f455a8a0d19822cf45838dfb001a1a646698fe30b360f447558df30e5e36e481d8a6501f6332a8b5cc9721ea2dfc55c8ab70f6645ac3d98c9721ea370c75d8b7f1646287421e8ded20f22ad46758b0714f244cc67790cd21de1b3c5578d55235645428b5cf911e1245ac66183d5156a2c1c70686991ac212548798efc955f29946874a3d992e43d45bf8c8f1aba347468b8bad1bda0ebc51e8aaf1b9228f2557d03109721d843728f911a4a330c7848ceb1aa641bc2c781e11d7230145638c97064228345b786cf167a2c1c706800d0d32334c7f1859b07a23aac6f9872f1a1e3564532878d1c4d372664b90f516fe323c6e48d5d1a3a43d45bf8ab9156e2c1c85190cd155e3b0a6e4cdc90f66325c50e843d223241e26e4cf911a4a3c24675906f07aa330c8b5cc0522d5428e58390a2947b325c87a89c721423adc7858f931f2233ac5128a1d144e290451e8b99180a37248508eb721ea271c7c88a1d173230148b54dc9a0620a748378c2f1aba29e48508eb71f26)) (q (ReplayFast.packedGroup 6 0x2c546788ae1219a1f2c6504ae19b1e2b748db8ad71a3a325c5bf90d5162e357a58acd8f236e347464b8b7f15ba2b5c58a8ae113f12c5686690d5162e357a4fccd1d236e35744fc8133162a09747d88d6117c2292c55a4ae19bda46dc56e8ad720462984687503593b640d2525cadd236e28f45828e0c962b2b748db8a3d162a2b1464e4b17a36e2b7451e8b17162a468a831c61920c532868db8add147a2c545628c9d19422dd28dbd1b70b1e354c6758a4b15c227cc56f8cc7172946de8db8b55204d463669f918c96ab363c8bf8d1d0b3e2d547c58ae115be2b7456b8b531f1227cc6638b9496a734748bf859f16aa3e2c5a989f90d9e283446c8e36a0932cf47524b539bda2d4c5328d0e96ab2d5468e917f2092297458c8b3d0f66382c5a78882a0932d545819049169e220c61e8cbd1b9545a659e9168987b09144fc86cf141a38da5a7cae115be3d92824cd8f16a633ac5aa8ae115be2b7456b8b951df640fc34c904920de2bfc8b14b5395c22b7c52589f3198e2e525aacded16aa2b846788a4b13e62b7c6638b9496ab3aec8db8b5514f233bc5a98b4f187a363c8d691b71a3a45fc6b489f902662b8456f8add15ae2e548138efb207e29a44a782e70a0a292c6758d530b1e46cc6c78adf15c22e5481f8a4b19d6354c2c78d1d1df61b148db902714d245fc4fc86cf0b3e2c5c58a8add15ae29246f68adf15c22e5481f8a4b19d630dc5928ba513f204cc6ba8d0e9493372c5248e771f1546ce8668c0317ce3ec47c68c710c3236b46e58b330262398261ed0d1204e29a461e4e1d97e60b141b38fde991b29848a64a71942235bc5e88ae49673310459c9066964b2b8456f8efb0a0a3afc5aa8e9b164a31045384e9b8efe170c6d651ad9d762d5453c8cef16a62d3c8d690d11d3632346c791b722fe27e43678d1d0b3e2b7456b8be71c3a33ac6a9858f23664334170862d1f16372c8138a69149146ce5708adf13e6331c5ca4e1d95c22b7c52589f3198e2e52646cded19e22b8452589f315be331c5ca4e9b9d3632348db8e1d204d32366f68ae115be33c452589f3198e2e5270ec9f9026629a47d84e9b9bda3a6c75d8b53169e2d5468e917f14f233bc8d690d10b3e38747c584850c32372c2c78d5319d6323274dccf1191938768db9027191a3aec6f68b53169e2d5453c8cef235a43445708adf19d633c46a9858f1a0e340430c8dcb0ac618b432d8d2316fa38746c789f904222b7456b8f89219a2ee474d4e1d93e6331c5ca5027a04e2b8456f8c75a0022e52646cae1149627cc56f8cc7172946b66f691b7204e2b8456f8b95207e40045258cf114d230f65f489f902660b147d851b795c22b7c8db8ceb149627cc6638b94963335a41268f8c96372edc7694a8397f62a0c41081071fbd46de75d8d530b1e46dc5aa8d1d22fe29e4677859f16a62d3c5708adf1eca029c31f8b3d16362c647c58c3d0d6e46b48684c3d958a18fc56f8ae11eca029c59e8b1b1bee0c1477d89df236e2c2453d8c3d02b22e5a58ccebb1b1e37b456f8ae11eca029c31f8b3d1636315c5ca903f14963bec2ad89df1612354c2c78d07236e31a45aa8a7919de27e41ad828316a62d3c56e8ad716322cf48bf8d69191a382a58cd0d1163246b46918bf522762f345dc8e83219a2dd416287cb19e146b662b91b7027a46b46e550b386ce2efc2418bfb1ac5323668e83f11f1946de31f8ebb236e2d5468e917f14f233bc6b489f9191a2d4c5a78f8d150e42cc638870b07e231d486850b3a2fe34746b48f8d216602dc5628b0915c22b7c56e8efb13be017c7cc8e98a1672c248598b3d1c3931d65f98fdf15ca276c63a50b395c22b7c7a282d898eb348c67d4ee198663e52679cbbf001e44ea58cc9f916a62d3c4708ae3218944ee5fa885522752ca66f88b291ca946de75d8d1d22fe35a47c691b716aa29e46778b53169e2c6458a8ae115be3bec5ca8bfd0ab6141481f886d149633cc6758c571aa6163c6e591ad21a2310c73c8c1707e22c2431f8b3d1dc239f28d6c9f917e61e24876504d9fbe29647694ae5831e43b258dcb1b162a2b143cc51b796322c545708adf17fa21b41468cf29497323c56e8ad721a527e675d8b5516a62d3c6bb8a7919dd39fe53082c522992d5e6188dfaa2e72cec755518d8d4a3952567cf5f1a862b3c6794ddf9b12377a85bcc8f1a9a3394670502599ce345c2cf4c919f162c7c6714d35998a352469a4d6d991633245ca903f1a92355268cd0311abe44dc6758d19147a408c57f8c2d1b5237ea68ccc831a32418c68e90cb15fe30345858c6103a609146b690a1127a2b1459e90e597363a6268cd13719d63e4c8658b7f18c234648259023192e2dfc57f8c2d18c2439485085fd1b023c22872cb2115fe192c56290e5172e324434f8f311b41346657f8c2d15a228f43258ac3172e06c46518d989d77375475d917f1a3235a2813cadd1b1e2b5c8204cdd9b1e271a6eacdd51ba63ae466e9025204d27ce4f889ed13e6342a893cc8b19923eea884cbeb1b55417653c905ca21728845139011a022402a6a6ccbf1a0e36725b1cb631a4a354c6754e598ef239628d0cc2919bd440e5098bbb1add368e5738de2a1f711dc86e519da0f246747375047853a08a482350e9951243a283cc4d71b92366c5a5907897570c345618c0501861e7c5cb8bab1cbd) (ReplayFast.packedGroup 6 0x2a1c6848bd717ee420464489ff1b2a38cc1f49030a267343c6ae91050266298430c8fb1179e2b92684cd471a66080a68ecc4d1f8542b68db830d22a2312c6238c9716462c8458e90ad1a3a0c348a88cc116462dbc6438d091ba63ae40f0858f1aa644cc8b28a611b7144ce68e8b23190e34246e98eb903c2163c6a98ceb16fe44cc8258b6f026646f455a8da91c1942b668b8a7919de42b472390ef19d6351c69990251e4a3154706800d0d3236bc7b38cd31ee23dcc64c8ef9219e11f47a5911b1bba080a867d0cf18de2b1459e8da9193a3a647058eab204624f488b8de0a19f0c4450e87ce9e4b454430c8ab517c23ec444f812f1bb23d5478887ad1e4a2c8c53c8cef21de33ac64b8b7f191e433c8538b2314f233bc54f8d7721de33ac75d8c9716fe42ec5538d5f183e408c8258477146e468c28f8ff3120a416a853cfad147e34948058a3b04522fe46af8ff303e6429a867cebb09ae2c8c53c8cef190235ac63e9079217630fc6ca8d5ea04b2c8c53c8cef1c8e43bc6da4ce79a3a29e46739075219e4092823cd1d2049363e6c79046a083363c8204dd5974e37525b5cd1d14520a745b54ff39a3a3fca866cd8f2199402668e863516d642147c54ebba0123aea66eccdd1e153e466c78f909bdb37b46784ecb9a3a3b2a766cd1d1d993ce668e8f389e0b34747824b9999ba2e6277ecd1d1df9375e68e8ce6975f33745d74eb59bda3ad2687cded1a1d33be6778ebaa13f34746844bad9a3a2eb2723d0ad0c3204cc7d88bcf15c942b668e8ded15722adc5308a67156a383434c8da91dfa36d468790ac9a672dfc50f8a252015351e5bf8a21144e402a7f1cb3d1c15459668e8ceb018e04cc5bf86191f623f0c5f08ab51c1a1a648b2904b07d239047f18ff29dd328446b74a8b97c2299c7d851339a3a2dbc141868d061a45445268c9714de28dc51d913315162a345498a971dd22f545f48be1202e2ad46a38d431bde3fcc69987531c8d44ce68e8a1d192e28e45108a1f16de04cc591830d22a2312c623913302660c348a88a6722ca4142899cab5062238342ac8699193244cc660909f1b7144ce5b48def1fe644cc1018db514c205f430c8fc29b6b36e466051659442287c6608db922064592883cd1d175a0ebc6808c9716fe2f845338229053a3ec48058ceb1aa61864883858ea15f08a414e900a9d7b42bc75e4f3796fe407478450af992e2dfc03e80e3201546de6f691b7198242bc6868b7f19e23e4c78490e720de3cdc6ae8d17164629e4873906f1aa6163c0f08eb9161237ec7d28c1518322f546188c2516d22e946ae8d17164629e45858b0919d22b1459e8db51e8e321416c8b611d55439e64b8b7f124e213480550af9a3a46dc6ae8b09220a04cc68b8a79175a0ebc6808b23167a42bc6f691b71aba2c24882813316fe3cdc6fd90e717ce357468b8b2314f22c2c59e8ac5161233a488281331bf63e9460a8c19186230945b48dd71aa62e942c781e11d7236d46428b611e8e0b6475550e797aa30947848dd7174a3e4c6ba8d0ea15f42bc5f38b812062439c6a9906f0b1e299c0f08fb118e2382c162861911062da467d8d2d090a46ba873cd5d192e307c882813319822dfc675904b143e288451c8db91762080c1b38b1aa15f34746ae8b3d16122dfc88281331a2e29e45d683af1a022c8c7848f9319d6354c837858f17c2299c0f08fb118e20b1430c8a7d16d233ec7058d1d19ba357453c8b7f1e123e4c6758d530b1e078475c8ac51a2e2eb41d78c9716462c3c586855b110632ac6968c9d1cba31ac2428563206234a4857822921ce46145d74b8196fe325c0a6807d01c641bc5c04f379a3a2c2c59e8ac516122ae45908ab7001a1a641a68ca31b5236bc7b38cd31ed23dcc77c889d1e6e3a6464e8e0b1d562ffc576893d0cbe2dec7ce8e7515e22d2c8708fbc9b6b34746ae8d17164629e45628ce9220a0d6c5d683af152225546448db51b2a34a481882a917ea2dcc7214dd7961237ec60a8b0b167a2b146608db91e8e298416c8dd6a36f325c5bf9171236e441487b8d17042204cc6e98b091d7207842c78d5319d63e4c78490ab15a2412c4938ab516162b1459e90e519d63e4c5848cc119a63da47058bff18e243246dc50e5801a37ec7d28c1515d64392855cbe71aa633ac5bf8c8f2046349468e8c97109a2ad45848b23215636a47f98dfb14f22ee461890ff1b5546de64b8b7f191e46dc7c98f09203e3aec5bf91b71f263c245918a7919de325c6608ad1215a412c50f8a2100fa249c6af8ab51b72437c5828cb51c1235dc3f18477174200346518cd31ed222747058bff0cbe437280fd0231a4a038c60f8d5ea2e337b45bf8c8f1982343467890ad22e2408a8dbcded19d6343c75d8d1d164629e467791b721de04cc5308faf02fa407c75d8cdd164629e467790ef16fe2b447028c9b1456437c5d7501fa03e443c82c90ab040640cc7f9501f9a3a2eb41d78d01203e34246e98eb903c2163c6a94a479d7633745918a7919de43bc5bf8ad11c0a326c5158a469fff363c64b8fff16fd46de6c78cdd16122dfc5ea8be717c22ad46fd8da9219a38145d74d1d9b1e34748db8c9716fe2b7456b90d51bda34748db8b1515ba2b5c8118d5d147a28d465087cb061a418c67850d5a19a435458b8d5e962b37b46c791b715ba2b5c8118a3d16fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x325c55c8cb3141a28e487ccb99200127be8828133230e31c468b8e3d236e28f45d683af1a022c8c55c8cb313de33ac53c8d53174a0b142c78b6903c230ac67d90f9220a1b3c6cf8d0ea1f340046878bb102fa337482887c30c5a41bc58390f91c1927be4f78a4d220a109436791b7147a2b4464b8b7f1f26412c75b8a6f147642847138d9f10ee29f45408ee5097a3fdc3198a76a1f3275c5ce8d0321f239ca71ed1b71c7a33ac73191712196428453491951cc645c48db90cb214228f45688b7f1c7a33ac825861914de351c5348245141a293488d889f025e37647aa80570752389c6cf89fd1fda38cc1508ddaa237330488d8db8a32b37746844e3d9cc645c48db90cb214229a41228a0d18b628f45918a791c7a326c5158cef179a43bc30c8ee90d9e04cc7e1820313f6389a731ce63236e357488291951b8637b430c91b71b8637b40998a3d15a22ae46598d0f1ed246dc6e18d0f1bc237b409986cf147a2b445bf8a0d048a367c6da8fb117ce2eba7b4d001173233745d88db49cc7357488281330d9e46dc51e8ad1192e33045bf8ceb1a1a3e4c82586191d6e28e46da90a1048a29a471389fb1f85370e51e8ad1192e2dfc7c9904b1d6e370c78451959aba441436791b7147a2b4464b8cc116fe37848ca86191bda398c75a5195a36e28f48ca906f160e30bc6ae91050266316c5908e0d001a275c6518cd31ed23db47b88df9173a22746e68fa9153a2cf48db8a3d16422c743d98e0b1ae2355a54ed031215a37b4687914d174a1f0c2d98a9c9bc346dc6608de11f263adc8508a6514d23ad26f0cded14c2343a8cacd5d220a04cc8db8c471bda18645454c47947a2b4464b8b7f1f26412c75b83d52141398e7c9904b1d6e28e485082451b3e440c6844db5992e28dc7748b6c9aaf43745748de29a3b12546178b2311421e7c6ab8d1c96db287c51082029ec7325c5bf904b146e28e46ae9105026629847e1817d1a120d9c7694c119bf22e7460850ad947a2b4464b8b7f1f26412c75b90ac98231f0c6085013947a2b4464b8b7f175e3374856c6e521412dce5918d1714f233a4882835b17d22dcc5f98e829a3b43ec7664c119ce6304468e8d109c23241469451b78c7e2dfc8db8e11215a45c48098e11215a45c45338be1236e3d8c5b68a671b6a299c5f08b23161e2c3453c8cef21de04cc5ba80131a5a387c6388fb09b6b33ac6da8ac516122c8c5878b0d1cc62e5c6af8a790026345c696900d1c3d2db68a88e3d19d636d45b68c4723293d8e5628b091c2242b48b88a6717c246dc5908b1d172e004c7b18de116122e5c0098d2d13be32ac5878b0d22ce325470f862d111631c47f98a6717c22c8c8c28ceb14f233bc87781331a4d46165918db52046357c53c9185220a345c6448b69004643a26f0d1511bc245445338be1192e2dfc6da8d8f19d642f409986191f6137865b68e3d19d6311c6f08de8a027439c6759013164629e467790ef02662f845338e3d161e2c347038c711c3e104464f8b74a027404c84f8dd31d7207842c78f36a1cf2dfc7c990e71e1138f68a88b2314f233bc30c8e3d21dd2db66af9105026618647d84e639cc61e7c5b68da30821373e7c88cc2a15b384485691b71aba44140998de918e22a2a6f4cb09167a37a2856ce1118aa46dc5bf8ded215a3e4c87390311e12311c8cacb09236e2c8458e8ac5167a2dd48b3801303623d8c67c9194988f2c2462382e1186e2dd460f8daf204615dc6e78aed21b938468db8cc11c2246dc5bf8b23226646dc60a5133956a27dc53c8d5d1a2e354c6aa8d9d03c244cc6608e691b7144ce5b48b09175a0ebc6808b3d16ea06c467c8e0b06f644cc67d4e119a1a30548374e6994c23574882813317d20b146934e1d950e387260acb0b16122b1459e8b75173606c460a8ca31bf5368e67a8da2a36f2c248db516595163432856ccc11a1a37b46da906ea36f46dc1868bad075e34046608b23215a34346f6917114f23e4c6ae91051a2e354c063858f03c23ae467d8dd322ca39a46ae9105018e17fc3c48e109cd32da461b8db520de383434c89d7069a32646818e691bde34a41f489052066390471f8d0918e212b47c7804d1b5a39544318d94a2cb2eb41d78d01236e0c3466090ad1a1a29e48b88d5d1aa6163c0f08cfb1a2e44145919165215a45c481891b714f230dc1708fe31aba345c63891069fc72eb41d78cc11a1a45c46ae8d530b1e078475c91b71bda40c47f18d29206a44128b2cb690f122fcc5724d95987e3ce2720c3e91c8136d664b90af16fd41366898ba89fc70b8461b8c071bde119c64c8cf50d8a39cc73a8e6f15d2037c811513d986e44f46f75107964633a48338c89152232148be8b3d1c1545f64418cd31a0615dc8be8daca0cf30fc59d9066a15b46dc1868bad075e340459190ad14f2357468b913319f6078488390311fc60b145b482e1175a0ebc6808cfb03c2163c6a9904d19d62dfc6aa9105026636d45408d9d14ce41440be8d09192e2dfc6908a11209628dc769504d9b7233027f1c58f1aa62dfc6aa910502662a2c6da8d9ca20f35745d683af1a0244cc67d81e10b1e354c5bf8d55220a04cc8838d9d1b6b38340068cd3220a36d46388fe29b6b33ac0998db514c23ec47e18bcf179a05f46848367209944ce6ae9105018e345c53c8b230c3244cc5388ae5031e) (ReplayFast.packedGroup 6 0x378c7708c0706122ba45738c711a523e3c74e81691ab2087448281d31c6938268db8b01140a30347048b0b22c600347fd91989c13351c6758b7f221e2e048188d4719d629e45bf910f1aba345c5918d530b1e078464d91b716023ae467790ef084a281c5008bad075e34045628e0914ee285c6448c9f19f62a248c1893d15da35648d181d318d6147c70884bca3332b148cc4ff7983e40c250bd1b71602285a64dca3d236e2eb41d78d011a8e33ac5bf8d530b1e078464d8cfb0c9628845138f9119862b0c58090f3036233e465e4c9b96fe351c675910f1aba29e468b8b2319362da43c48cef190643ba6afcd4719d62c8c53c8cef21de1e24641cbf315c9326e51e8d4719d62dfc8878a271f22326c78491b7186a28846618b0119062dfc51e8a21144e3e4460f8cc2990740c45c08da91bf5373e8db8c351602192c42c849b1ac9326e51e91b70f9646dc61a8a3d1602071c7ca8cad00262dd2887ca271442443c64d8dcea36f46dc51e8c831aba357c6758c9b190635745918a7919de3fdc6af8ceb213e38f48a890f70c5a46dc51e8d5f19d6320c6ae9171148e343a87bd0f7190635748b891b7219642845348d1d1f5e2f548db8a3d1abe33ac87b8c831aba45c486590a114d229f48c38ba51a3a414455a85b31c0e31c471e9151161e2c347cf800d1a3e04c472e509fa032354c84f910c9a3b357c6758a7d190635748b8817d1a1d381e6af8ceb1646320c53c8cef21de357470390351fe5357e71e8c831aba45448db8a3d215a311c6e18d5f156a2c1c7068d611a3929f67fb8c831aba46dc8658e3d22a22c8c53c8cef14fa28f45688b7f1572381451590ef1d6640cc7f98e0718e22a046828baf1116444489e90189c0f320c6ae91b7147a381487b9171219642845348e3d22a22b445bf8a8b1f62381c55a8bdb175e2c1c5d2888b1c1a16cc60889d69fef320c8db8b2314f233bc7fb813321de33ac51e8ad116fe412c5378d471bb2015c097889f1aba45c416290cb214229a45268a7d150e2fcc71883671a12376c7f689d31b3d43de6418d5d236e2c8c53c8cef026643bc6758a3d1b86311c55a8c2f1c7a45448568d5f0f3e31144bb8d6114ed3fde6418d5d22e20b145f491b7219642845348fb0990738f48db8a3d1982339464191051a2e04cc7fb90f71bc246dc4f790311dca28f48568ceb20de3fdc6f68b0721f2404c70689d7175a0ebc6808e3d1aa6163c0f08cfb229a343a87bd0cb22e2454487b91112142374c6758a691d72311c6e181e1156a163c7d88be917b6333c53c85b3185e2c8c5b4862d1822275c7cf50f9947a2b4464b8ab921f232ca8a6ca79220a04cc68b8b23229a2e942d98c1118d218b45b98b6893df27bc8db8cc1212e27bc7fb9105175a0ebc7b18d530b1e078475c900d074640d4694500da01a27bc8db9178a12f34346f68c471b8641bc8db8a3d160e38346b08d1ca2f328f459188a122f2425c21c857721f63b2a806ca791ec627bc3cf8b231a2e33a47fb9105026646dc51e88a114ee3584806879f114229dc6b08a8b20de30bc6c8500d990a2a44644900d14ba299c8c04c11985230427b1cff7236e28f45688cc119d63d8c6dc500d91422c8c5878b0d087239bc2bb8d1f201a397253bcb23092a39d4737847708723b324f7cff71c7a46dc51e8ad1175a0ebc6808cc119f607842c78d5319d634347b18db89fef345c8828e3d236e2eb41d78d0119822c8c6388ff713de3fdc8828a7d16fe46dc51e8ad1192e29dc75c81e10b1e354c675904b1a1228dc5408ed293df33ec8a88d3703c229e42c78d5319d634348568dc31a120b14818903316d20b844f74a779906374c84f8a791fee31c468b9105236e2eb41d78cc1164629dc84d8c831ba6427c53c8c711a2e46dc5918b0f161a36546418dd3213e29e46388d17236e2c8c5878b0d185e3ce46178c710f3e445279cd031215a37b41628b690c5a2c1c6fd800d1a3e04c472e4d9593ee311c6f682c516d230dc3168ee5206225dc72e9107016a1e9457c8cf91ef23aa46d68e5516b6365284dcd5319d634348568d09058a40c45b490330f3e27ba53bca7918e2345c8db8a3d15a2325c5918ab91966370c6f682c516d229dc51e8b23161e2c344bb84851cba426c3d285770cea1a9473a8dad0aa611dc79c8d3b187e30ac72a4a77a06243e480949efa27a34a287cc07d117243e2772ca3d15a2325c55c8cb3097208a487c4ff798e238f48db8bad075e34046608ff718e244140998d1714fa38f45bf91b71aaa2eb41d78d011982339464b8b231dca27bc8c38c6114ee3b9453e89ef18c24414099918718e2345c71e8bad075e34045918b0f161a3adc8548f9314f20b142c78ceb16d207845d28cfb1856343c5d8817d19ba414431689f71cba2c1c8ac841094ef428419080fb14ee31c45bf8a3d1aaa33046728b0f161a398c68b8c83175a0ebc5918dd31ab2427c53c82c520622da424291af0226347c2bb90dc9cc73ae40f0858f1aa6333c6758c471b8636746148b071bf6003468f8e5d0f2a387a53bccfb22a2078453c82c52062163c5b48d53199e30ac6758c471b8636741708b07220d3fde6868ded22e2354c8568c471b8640c42c789f703c230bc67d879f222b2c3c5868b0712ee44546fd4ee5a36e2ae46598a6114d2400475b8d0f1f2529f68db8a3d15a2)) (q (ReplayFast.packedGroup 6 0x2eb41d78d291b65325e7fb8c3916fe35545b68bad075e340464b906f156a36746758a791aba07848259105170a3ae467d8a37050643e2579d1b7038e31c4659864b16da3fdc61c9119226e2bcc5bf8b2321ce33ac53c8db119de381481d91511fe63dd45d781d3018e45ba587cb0f16261bc43498e889fef2db459e8c4719662b148db8b01181a2c8c5878b131fee2b4465b8b3d19662b148db8b01181a1f2c5cd8b74996f446489b8cb71e8e2e6c766825d0de21a4c16c8b971d3211dc861864b15ce3aac7058a770a3e2d6c0e38e899d123ab289bd13720622c427fbcb3d19662b148db8b01181a408c3e58b9b16e9408e5b68cb3192e2dfc8118ff721ce33ac60f913717020a747c88f089fef2db4659906f156a33ac75e8ff6a0472dfc5b69023219a33ac7ff906e96db32cc8db8b0115722adc5b691b719662c046d4916296db2db48db8c2d16162cf46238cb3158a2c046068ec316162cf46598ac5236e2c046068b9a9d873b0c74c4b6da2c63bf434c518f880e463a623c63f196746dc6068cb319d6311c5b68ab516162bfc850814f11762dec0069162a14346dc6598ceb188e2db455a8aff1f263adc8508c97147a2b445bf904b1472370c8568cc11b722c846668d811baa34648a891050d9e440c6cf8d0896db32cc6758f931d6e428464b8a3d15a22dfc8258a39188e370c8568cc11b7235548db8bad075e34046ae9031220a1ecc66686cf160636046ce81e119f609146cf910316d932ce8db8c0d175a0ebc6808b2314f233bc5818b3d21de32cc89b8ee520de2c2c8658d5d1a2e354c2c7916303c200346698b7b197a053c67d8e0b18e2071c6418b68a19732cc89b90ad1a1e2c8c53c8cef21de1b3c86590a11a660c945004d33a19642845068cb3226e325c1908a79147a2b446998ee520de42b46879013164633bc87786cf236e2c0c5028ab91b0245445008d9f1d6640cc6b78ff317822cf48db8b031646458c006869919a6326475590950e5e3c1289bcb21226d32ce59e91b7160628f46068b210f6632cc3d98b2314f233bc87786cf167a46dc5818a3d161e2c4c6198e67161a33348378c4721ae343c68b8d5d2196454484f90a11402444408983090636330c6898e6a996732cc8378b0b22c600346518cd31ee62dec44e8eab07363a8483681131f3932ce64b8ab9229e32ca666d1b718661ecc59e8b03147a30345909163199a003423b811315de3dcc7ce8d84961b46dc6198b23038e0b8470590670ab645f478251119aba44446ae87b3164629e467790ef175a2c346a9858f03c23ae46e98f8f220e00741418e0ea20f3fcc28f81f3159e081c54c8a951cea39bc23b84392189435e8db8c331cce29e459190d7220e36c41848553063641346615107a36e30cc8834cc38aa60c6c73a514fa29e0f544938cdd2001453e51e8ad1192e2dfc5cc8baf0b3242826d8cbad075e340453c8d5d1aa6163c0f08cfb1a2e2c8c5b4878917ca3ae46e98cef21de0d6c7c7801d1b62453c5c24db1964629e467790ef06b62eb41d78d011aba345c6a98ce916d2163c64281e102da3ae467d8dd30f1236c28a7c023229d44de6ea9031226d441e0e382e1220d3dd617b91b7181a43bc7ba8b1199d62c427f8ca4f1fe134ce5bf8a1f144a34cc6618f91145633aa588d0e715693b0e5bd8aeb1d8543e68c78d28a02743e48094ebd9d7a2dfa88ccb7f192e2e047848baf1f2608a488c4c9b97ca3eb26a3c98b1dc12806506917b207528165918a05140228846a38ceb14f233bc8778c9b15a22e6458890a1221e2fb45358f4ca21f351c675906f236e2eb41d78d4719d629e46a9858f03c2443c5108c9b15a22e6458890a1164633bc87786cf140628046808b3d1e1a33ec687824514ca389a7a6cbc51e9936068db8c331b01443e6a38ceb16fe443c6af8d4719d62cf48db8b0316223b948379163001a2c2c606814f16f5357e3d99030962318fc8db8b011a8e33ac53c8b7f221e35746a9858f03c22c8c68b8ce919de43bc5d683af1a022c446af8cfb0c96373c5b48a17190a2e145f88e091a8e33ac53c8b7f221e35745918d1719d2285c6428b85175a0ebc6808d530b1e07846af8cfb1b9e2da48db80231a6241ba704ce0918d2326c5688d4719d629e45bf8d530b1e078475c8dd3164633bc877835b144246dc5d683af0f3e0e8c2628baf1a523e3c5f58e031c8631c438d8d65184e2e92704cae32061285e5d683af1a8e33ac53c8b7f221e35746a9858f03c2345c5918d011abe33ec8db864b160230345488c89142e46dc70485311ac9285e65b90309c13326c5688b7f144246dc6168c3317022eba6afcd4719d629e45bf910f1aba354c8db8b0119362b445918d1719d233bc877897f144230345908ac5167a357c59e91b71602351c6758a7916fe443c6ae8d531a2e2c8c67790ef0f6e280c5028c971c122c8c6a38ceb14f233bc8778789190538265b48c35038e382c16c8cd91ac2361c8b18c4d13ee343c531866b06ed357e6af8b69186a071c6f48e0b0f960b645d78f3b19b2327c6b08f411b0e3a648b18aeb15ce27dc6878f471b422f8c63e8c0f18a203f46424b11a36e2c0464d8ad11a8e33ac53c8b7f1aa6163c0f08eb91ba62c8c67790ef018e28845d683af1a022c3c5888e09175e30cc3e58ac5142e2e5c67d869f002632945ce8cad1cbe) (ReplayFast.packedGroup 6 0x323c0998b6f14f23e3475d9047075e3404683858f1aa633ac7c98be114ce33bc7c388a31bb21eb426b90c1143a349484685051da22a846ff8d77124e3c2459490791b363eb45f982c51562396a768cab902662dbc6478a791d76411c1d78d011a0e163c6a98ceb21822874692908d0d8a3e4c6778f87113e353c6b58477150a2fdc7688a3b124e3bbc7848fcf20f13b460998b6f1f1a2f845338a7919de37643d68fb51f5641e462989630a7a3b42857cf8b215e42fa594cc3f186e0b845944fcf85c24372860cab902662dbc6478ce11d76411c1d78d011bb21eb47c9904b2016341c2c78d5321822ae456a8ad31bee2e545128eb7109a10f48028dc1180a2b0c3ae8fcea18343046dc4ddd95722dbc75d9047075e34048858d889f772b6c56c8fba9fd72f845268dd90f5a04bc5f68927176a428c7f58f1c9927402c4f949eb94f227ac8bf8ab9192604cc5b78dd900ae3aec26b8c5d19de353c6ee904722560ebc6808f211f16283c7788dc905c23e344b1853d07e236b452786a519f6334c7e38ff522322be47534ef182662dbc6778c9318ba135c7788c8093d727ac5338a4d1bb22fb47ed8a11150e3b9a7facd370d961cf47fa8d58949f25dc89b4f2193da27ac5f08a6702663aec7c390bf053a08a476c4a0f957204cc5b78ebb192633bc6a79047075e3404683858f1aa633ac7c98c5d09ae32046ee89ed13d62f845338a4d1f0e37640978bed17ee3e347788aa71b920fc45078ab902662dbc75d9047075e3404683858f1aa633ac7c98dd90f5a28cc55490431e124502507ced91776283c78e8ee31fba23c459e8f209de32fdc54289ed13d62f845338dd90f5a04cc75d8f871f5a3bc442f85d31db13c8655c813316de3aec82383af1a02227c790866b149e2abc7848d491d7233ec242897722fa382c7548b0918e61cbc196916d1bbd33be5468cee98bb2d2c5a68d4f19dd324e8bf8be114ce37643d681331d762dbc26b889f15222a5c60d8dff01ee31f46ee8c93149e41841d78a8d19de32046cd912b1f1631748bf813309ae37643d68c1b152e2dbc5488a8d19de227c75d8be118fa3204830912b1f162e7e3d984d7169a10e46778b9f23392a3658f8f8c98bb2ae40998d01025e2abc6a48eb919f612144bb919d109241f46944a4f93da27ac6ec87ad02663aec7c38da7124e3b627fad17b1bbd37765338ddca18b01f46cb4a95952a2b8c5b790469533339c54a8a992189417659d8b071c1532ae0068c31160e37ea77bcef719562b043cc4d699ad22c7c82e8a7916d240648234ff98e462ef46b14e299d6a343460d906e96cf0c9405b8ea8a1b736b472a845b182e436a815cd75199d451e514914695272a4c54a902a9eff29845f38f7e9a4331bc6904b5f94d628345af515f97e6063c8af502d94c640b26b3cc331602359a759cb671d6528b65168e28951f2a3c7fc4bc7978e3fd27e8cbc71fa13f965278fe49ffb28647fe4feb951e3faa7eeca8f1fb93fbe50c8fee9fcf2b347f35069959a41a2560cac118b9318e53a8a8d18c53e366b48d171f1944ae68b859e994f31bc6534b3989be2ce288ecb07223937a631f8de8a127073c84950f3958a43ca7fbcb051bf546965de91a4a2f728348bd51a9941a46a265ecb03197940de5449036a1b30f5486c507194c641c25fcc40717f129c630c8a70a2c72bfc8b1514594264512802cff72009414653390509fef3fdc4f94d0b9b12342a8a0cd89228144de59e8ab90c5a2d4488c8b5b14f6364a5adc1ed032e3aa45ad8daca233258c29e8ea919aa36b2591c61915c92b4675b8ad11731403e8be8ea6a1a7434c6474d1195962b3468850759bae167c83a8c891a2d324e26b8ebb1a712db659091351aa63432590ca1d1aa634346c151b7875e34a26b4cd6922ff2ae48bf4cb38a62351a623c9d71a06395260dcbe502da31f25d7cbaf1e113fde7848a1f144a2ebe5d78ad195a23e4255ccab91fee306c6098c4719662b148db8b2116da1f2c5ba900f19252db67fb8c3b1872304c5b68b3d188e32cc56291b716022c8c5909119226e44ac5b68ff71872446489b8c3b167a311c6598ac5236e2c04591864b20d632cc8db864b16da3fdc61c9119226e30ec5bf8d55167a311c5808bad075e3404591893d15ce2bac5768c0f193a31ac28f90c31e0a39d42bb820719a6346c7058ba915e641bc6ce8c9719d607847c98eb919f63c243b48d28a1872db47fb8c39223244dc5768cb3127a2b9c5758c0f188e1b1473a506ba3061a7c4ef81b1193e41ac6558cf92186382c53b8c6b0a3e31c46348c9721ce33ac53c8db319de40d4877512b96ea44ac649869f13be004c0d88c9f1e6241ac6558f6119f2368423b8de921863aac53b81c70a3e2d6c756854b161d2ae67fb8c39196646dc55c8ab720463bf43e5902e993b311c6598ac5193a44047364c0f98d232cc8db864b16da3fdc61c9119226e303c61d8c1316022c8c59091a318d6147c7b982d90ab6220c79d8cd91e823c147b08c9721ce33ac53c8cef21de36cc81a8c711b0e368462880fd01263ab27b9cb6d1fee30e488c91371966468c61d8b3d188e46dc5808b2316423aac7058c711ee62db47fb8c39223244dc28f8c6b18d232cc8db864b175a0ebc6808b23192e439c6758a7919de43bc0638d530b1e07848c48eb89ee73b2c7b98f9c9b67))) (q (q (ReplayFast.packedGroup 6 0x2ae409989f316de3aec82383af1a02341c2c78d5319d6463456d8ad9142a42fe6758f931e1240fc5ca4f558266135c5b78a7919de35ac6ec87ad1836366c07b8a6318fa3ecc5ea8be31eaa45fc5318d6b01ee37643d68fb318fa2f8c5ea813316de29e46778aa11aee135c60d8d9b2256287414e8f8b087242d27aac9f3157245fc0998b6f14f233bc6b58aa11aee44ac71082291f160f5461f8ebb208e0ebc6808d070b1e354c6758f93215e463456d8ad9142a3c2481f8b94942b2ae456c8adb05c239545fe86a4a31b28c459090d32086377c170918d1acd3b6655c9076a16b2ae461f8b6f1d76411c1d78d011a0e163c6a989f31b26449417090b49ad72ae48bf813316de29e475d9047075e3404683858f1aa642bc8958cef1bb21eb444f8d4f1ad63b6450a8f55217e2a9c83889f3202245fc09989f316de44ac0568ef31f15404671090c7053a10f46c98f8b05c22ce46ef8ee3228244d2771cd5319ca34346678d6701fa34fc3528dac96732ae46a98ceb191e412c6708ce5199e03f46d690770d4942fe55c917f217e3884519813316de29e475d9047075e3404683858f1aa642bc76c8f5513d633bc6a7912b13e62ce414e8f8b16b6364a59ccab902662dbc75d90bf1c423b6482383af1a02341c2c78d5319d63e4c8028ab922fe04cc5b7912b113e29e475d8dd90f5a285486390611f163d544f98cef1a9e28cc8578ed9208e0ebc6808d070b1e354c4f58b5a9b2733ac7c98f0922822e325adcab905c22d4459e87b3218234845ad8b6d1b262c0c59c4eef99d63e4c80250bfa2fe3d5450a8a631db204cc5b78a791d76227c6b58cef1a9e44ac6ec8f87217e45fc0998b6f14f23d546778d4f225608a47c58f8d0a7a0fc44b18eef22fe2ae40998b6f1eaa44ac1148f8b14623b6475d9047075e3404683858f1aa633ac2ad88831a0636b4170908d20853bbe59e919aa17f27cc7798f8b217642fc5e78bcd1dde296477149f396de0fc47c64ef3957228c40998b6f1d76411c1d78d011a0e163c6a98b3d14ae3e328abd15719c1295e55c8ceb0a7a258c8cd855b1106340c6d682e1211a410a8cdc7b31d513d5650a8a6302662dbc53c8ebb113e35ac6778dd90f5a135c7aa812f17da41e46cd907117ca2fc48cd8fef1f5a28fc7108a3714763c7452b8ef29c432ae40998b6f1d76411c1d78d011a0e163c6a98ceb1bba227c6498f2c959f34b4567846d1cb9285655c813316de3aec82383af1a02341c2c78d53142a323c6dc8ce0942b2ae40998b6f1d76411c1d78d011a0e163c6a98db914a33eec8a0904493d730dc61a8fe19e0e34346704ed9826629e475d889f1ad63b645fb813314f23aec44f8d6b1bb23f845da85d314263b8a7f0d17f157204cc5b78dd90f5a2f8c53c8cef1d76227c6b58d4f2256377482383af025e2fb47f08f8b13d63eac7db8a5120f228547968e21177235b475c8d290d6e3b42710c12f142a3e1c2df8f1d1c423f7276ccab9026637745b78ebb208e0ebc6808f87109a249c76c901113e5285650a8a191e39324e5128c9293d72fb40978be313d628e40998ddd1d763d2c44f8bc51e3a28547968a4313ea45fc0998b6f225629e475d889f1ad63f847c58cef1a9e3e1c2df8bf920f23ca4634909c9e5304cc5b787b3167a43047c64bf9957245fc0998b6f14f228cc6b68eb9113e33bc8958ebb1ad63f847c58d4f215e411c1d78f870b7e3d545fc8d291b8e2ae46348b6f14f235b475c8ebb208e0ebc6808d070b1e33bc26b87b30a3e3b446cd83d9038233ec6fe81e71d4615dc6699077197a2db24fac5bd13e927ae0998ddd1d763e1c44f8a191fba073c7964a3997862edc78e4fe1951204cc5b78a7919de3d5485d862b1de53b463d98b3d16de3e34860c3f1223142be55c917f02662dbc8958ddd1d76411c1d78d0114f233bc7c385bf1bb21eb444f8a6717c2341c2c78d5319d63e3485789f3224e45047dd90c11f163b447608fb51f56353c6b59079150a2fdc1f88fe1208628e48bf8ab913d642bc685914102662dbc53c8ebb208e0ebc6808d070b1e354c6758fbb224e44ac8608f8b19de37643d68ed11d82353c5f08a671f6a41e444f8d6b150a2fdc7c683f11fc2410c7d589f31f0e16fc7948a1d176a3fac5ee8fbe94733cb45218dc7167a1ecc63491189fc304cc5b78ebb208e0ebc6808f55149e33ec30c818f1fc13b4655c917f02662dbc89590c11f1642bc7dd91411f1a29e475d9047075e3404683858f1aa633ac6778dd90f5a135c8588ddf1da228e44939043156245fc55c90af228204cc5b78a791d76411c1d78d011a0e163c6a98ceb1f763b444939043147642c46ef912b21823e2c7c68cef09ae3e1c5a58c81150a2fdc777907905c22c2439e83f1201d2ac66a78d771562306c6cd8c3705c22c2439e83f120cd2ac65338a4d026637746ec812f17da3f6c5438dda9da345fc55c90af026637745b78fbb14f23aec82383af1a02341c2c78d5319d645048588ddf225643047c589f31f1a3e4c5f08a6719de37643d6889f1e5a28fc4268fad200a41e461b82e116121cf41f890671aee403e4b1900ea1832ae48578fbb228204cc5b78a791d76411c1d78d011a0e163c6a98ceb17c2299c6779039217d42be55c917f02662dbc53c8ebb208e0ebc6808d070b1e354c6758be114ce44ac67790af1572) (ReplayFast.packedGroup 6 0x249c5188a1d16de29e467784d717ca2f846cd8f3109ae2dbc53c8cef17ca366c5f08bd507aa249c8c64f319aee3cc46708d83191e3f6a798d03d075e3404683858f1aa633ac6728d0d199e431c07e8f310d4a34fc8858b911ace410a798d03d075e3404683858f1aa633ac6d682e12009442e56c8adb17fa1a9285fccf5000d463661f903d075e3404683858f1aa633ac4f9918d15b62b6485f82e11caa2ff4352503794c62dbc53c8cef09ae3ed47d9903701ee31746404c2394f23aec4ad82291bcd34863d98d209cef0cd45818e0a97bf2a5c59d818f17e61e245438e310926306c3668b6f1f1a2a5c61d903d075e3404683858f1aa633ac89590e717be2aac73b8c690bfe0f64223801d14c23e2c8028c231e952f7e583903d075e3404683858f1aa62f545f48bdf1e9609345c98ce5199e13546c390b98d4e0d6466c82d91fe309345818c0d1c163fc485c50c3950e430a873d03d075e34046a690b721cd2aae7418aab1c8939de73b8b6f225617fc7c5801d088e0f646348b3b2216327479890ef19c2323c5284e7796de29e489585ff1f16007422383d918d22cec62e903d075e3404683858f1aa633ac7c98c231e0e3c245578d491d7234a46fe88491b661a643628b6f19c2339489585ff1f1631a481e83af1a02458c73b8e6f1a9a154c39e8c1b16c6377c1778dbd1995308e6068b3b1866308c75c8bf8984730ec81e83af1a5237f45bb88491b66301c7ea8fd702ba308c5668bc7007639ca798d03d1e623ae46a48dbb181e38aa798cc29075e34a46fe8db3180e00ec0ae8e72a1df40f41d78d011a0e163c6a98ce51a1a353466790af1919327662d903d075e34046838f07155e338464e8d9ca2172dbc89585ff1f16111c1ec8b3b160e442c81e83af1bf61a646d98d291d72449a6d9cb7710923fa2885d03d075e3404683858f1aa633ac61790049d1f40f41d78d011a0e163c6178c2522ad430e5f9818f1c6129be5378bc514f2189c5f98e311d06430c4ed8bb51d1d32465f983671c613cb66ee8ebb01c601f4796517f992245fa55ccab9221534d655c8d349adb2ae46b650b7957242da6a6cab91a992d8e55c8b629f8f2ae47e35177957245da662cab91989371655c8dc4a3572ae48d5508d9572423283fcab920fd41de55c90769e8b2ae47a24f6595723d926fbcab91bed3e2e7c5917e9a0f2ae46834ec995723b22781cab91e053dde55c8f769d7f2ae475f4bfd95722ff26e5cab91b953bee55c8efa9a932ae46a44dbb957236ea873cce51fb62a32779cef3233929de5a08fe89fcf3f9c7804c978c32303a579cb6f0e163e325d4c8551c85327655c903d075e3404683858f1aa6343464e8c0e9a371a9473e5157a2ae3c1a861cf1d1cb625547f74c9d957240f41d78d011a0e163c6a98ce51a1a32fc30c8cfb1a91415e8bf903d075e2dbc89582e102423e2c694822905ba415a607d0af17c23ec2573d0671aed2eb66728b7f9fb64112835c08111c22fcc7414d1797ce29847d850c796de239c7c64e2f95922b347804f53957245b4531903d075e3404683858f1aa633ac7a98f571c5e431c5058d6aa33b2ae481e83af1a02341c2c78d5319d63e4c8218f091fb527d655c89f4951b33848228c8f228145b655c903d075e3404683858f1aa633ac21e8ff587aa35aa778cab9148640f41d78d011a0e163c6a98ceb1bbe2e448308ad51e89283e1268f8c9e43298c857904ea01f14f46bb4ab18a9e3aca7dfcab9207a0ebc6808d070b1e354c6758f931d6e377c5c890611fd72b6c8008b949e530a748634bf99572322c6648fc716c927d656a8ad31e89290e55c8adb15b23d1251cc6e50ec22e1a7ddd0af151540f65b78ebb208d2e763f18fa49e9734346708c8f1e96450489a4aed8f3e0c340618b05196238345768abb0d32275c77e8b9d1596378a802cf931e123c1c8028fbb207928665c68ef39e1245028cbca1f144a35aa74bcab9053239bc83b857695db2c148088e7515da2bbc8cb8e96a0231b1455c908c942b2ae46834b91a1a6377a643c68d19c6375c6438b4d16a22a62830cad915a633b667690d2a24f2ae46a48d55224d2a5e54b8aa11eab2dbc6bb8ceea2e72ae43d98b3d169a10e47e98cd31eee382c5939172a2cb42bc3e591649c43323c6dc8ce09e9734345908ce115b62b646478b649a232ae435383591dfe35fc55f8d111df535ae8059141171234947edcadb15b22d9282fd00b1f76450482f4ee79fb63b9a857cab902662dbc8578ebb208e0ebc6808d070b1e354c6dc8b92a15f45fc55c813316de42bc26b8a7919de35ac6ec87ad1836366c75d9047075e3404683858f1aa63d2c7108aa913d63d544f9912b113e41847c58aa11aee30fc5c8917f02662dbc53c8cef1ad62a846bb8f55167644ac44f8ebb20c23e2c26b8dd90f5a306c6cd8c3f0a0a10e47f44b919caa0b846c94f4ba2fe2ae409984d716de29e46778d6b1bb21eb460d8d9b1eaa27cc5508d77167644ac44f8ebb20c23e2c61f80f714c62d348578f4b17222ae48bf813309ae2dbc53c8cef1ad637643d68c1b1b363d544f9912b113e3aec8308f8b154235dc61f9047075e3404683858f1aa633ac7c990af124e0f544f5918d15b62b6450a8f09207e2e525c8cdff17222f545e6901114163b7c63591b91fa6156c282919b1cae2cb453d8f76a023)) (q (ReplayFast.packedGroup 6 0x4a45f28b5b058a2fcc5378e5a973f2e7c5eb8b591dba276c7fc8bbd1d5d2e7e54b8439173d3b3e5b78a7919de3aec62e8f1f0ba62a6a753cea715f23aa289bcbe514c642bc1628fb0970f3c3c7888d631d5f136c6318eae950b2cec73b8a84973f2cec7f4855b173e2e1c542cb0322e52e7e81e83af1a02341c2c78d531e953bae54b8c6b0e462f7c76e4b878f6639da76ecb3b207a0ebc6808bf91d7233ec6948977074636cc3628e6e9937135c5b78a7919de366c5f28b5b14c6377475d8c9b18363ed442f8f1f1e362a245f88a3b1e313bce81e83af1a02341c2c78d5319d63e4c77950c7a18e403c35280071a7e359c7785037a06e2ce681e83af16de29e467784d717ae310c61f8d291902101c78c5037986a121472a86a5000e34fc778864b16023e52807cb6f201e3e325adcb5b13e640f41d78d011a0e163c6a98ceb206e2ce442f905e96732ce45f08c4f1dba40dc2498a6318aa2dbc53c912b19de3eac64d8fad21763e2c5c38a331552426477591570f662cf481e83af1a02341c2c78d5319d63e4c6958b091bbe2e446908f08970f2dbc8958a7919de42ec7c58c7917c242bc81e83af1a02341c2c78d5319d6402c5c38c9719ca32fc6678d49185633ec4bb8485167a34ac5848ddf0b323ec48148a81173e2f845b78a7919de135c6bb8c8117ee2a1489b8d9b20f20b147674b5ba07a0ebc6808d070b1e354c67590370926298c64d885f20bd327681e83af1a0232728abd03d075e3404683858f186e30ac8ab4eeba07a0ebc68082e1090a327664e8cfb235534ae5b78a7919de419c705917d1aed2ce681e83af1a02341c2c78d5319d640dc2498b391552417a59cd03d075e3404683858f1aa633ac81b8b3910be417a59ccb3916de44ac6958eeb1f1640dc2498a63207a0ebc6808d070b1e354c6758fab19362f546b590b585c22dbc53c8cef146642d481e83af1a02341c2c78b5aa16b35dc61f8b3b1caa37942824b39a06e40f41d78d011a0e163c6a98ceb1f2628628b6c2e122da28cc5b78a79207a0ebc6808d070b1e354c6758cef1e62377c5c88b391aee0a6485a4f3185c22dbc53c8cef16121cf47988ae6a2db40f41d78d011a0e163c6a98ceb1ad53bae5b78a79207a0ebc6808d070b1e354c67590371926124c5318cef1bba3aec85d8f291f6a3ecc5178bcf01ee3baa695d03709262dbc53c903d075e3404683858f1aa633ac8958cef1a5640dc8b68b6f0ab2124c5318c6f0086217c64d8f8d16de29e4677905717162cec6bb4d2b9f1642ec7948d6a99372dbc53c8cef09ae366c83c8c9a9dbb2cf48578d7516de124c8168a7919de41c483c90a3206e156476e8f8d22da2e2a82bcb6f207a0ebc6808d070b1e354c8958f8b19d6010c6c98a33201e3cc43528ed917212e2e5b7903d075e3404683858f1aa644ac7c58ceb0086364c519900f0d4a34fc669919b1db22cc45b68b8b17213b762499037207a0ebc6808d070b1e354c6758aa91ad540de2498b6f206e3b748518f8d07aa249c5b78a7919de41e489590bb1f1642bc6ba90569dbb2dbc53c8cef206e41e44f9912b21763e2c5188a63207a0ebc6808d070b1e354c76e8b6f14f233bc81b90791a5642ec63c85a70926298c8578be11e9e313c5b78a7919de41e489590bb1f1631e450e892707aa19ac76f8a3707aa249c5f08c4f143a40f41d78d011a0e163c6628dc520ca339466789a91b053b7e6bb8b9f13e6315481e83af1a02341c2c78d5319d63e4c64e8aaf20ca3c246a48ce51bbe33ec6678b090e7a121461590669e9f37fc7d586f31512174c7d78a4d1426287c5318bed207a0ebc6808d070b1e354c6758f931d6e37740be89811d663d3c5dd8ede9dbb3b7449383d513d646346bb8f8d167a295a76ecb6f14f233bc83c912b21763e2c76e8a3117c63fc276ecb6f14f233bc83c8d2b225642ec7c58c791462169c2498bed1bfe353c37985d315463b745da919d05c23b4276eca7914263b7476f8fef178a3d4282bc9f314622dbc53c903d075e3404683858f1aa633bc4f5918d1aee2cf452b500f85c22dbc53c8cef1652403c6d64ff196de29e481e83af1a02341c2c78d5319d633bc8028f4b1f1a3fc481e83af1a02341c2c78d5313e62cf452b4ff19aee30ec59d8b290d4a14140cb8cd31fe137164f9903d075e34045278f311b8a325c67d4f3185c227cc5b78b090e7a3cc2662c9f3142628c45b7903d075e3404683858f1aa633ac5c88cc520862c2439e8eb920ae3cc68be8ea712c63e3281bca31143e124c5318bed16de29e481e83af1a02341c2c78d5319d644ac67784d720e2308c7c59037124e0f5451d8a371e623eb463e8c5318ba353c64090451e6228dc51d8a1f14c62fb45b78a7919de135c8088d9b17e246c45478bc51eb141168228b912086442c50f8bf123622a3c5e28f58a217366c170910b207a0ebc6808d070b1e313c8638ee2a2172c845268bf723622a3c7ac5011924e40f41d78d011a0e163c8088ce5199e360c86380fd207a0ebc6808d070b1e354c675910b1b5a0b84802501199c2323c7ed4d8388ee0f544938a3118aa40f41d78d011a0e163c6a98ceb1f26360c6728cbf1a92404417087c31d1a3efa808cc9d1e1233ec6ef84850186404473a4d8399c2323c7ed4e8d9486423424a815d1d1a39d41788de29d1b195c7464f3187aa) (ReplayFast.packedGroup 6 0x3a8c8978d48a01f3f047f88bbb13e62dbc8958f8b14262d6c8078ff116b62dbc8958f8b1f823b64857903d075e3404683858f1aa646ac4f58d7522ad46ae75c91ab177627cc5098a31207a0ebc6808d070b1e354c6758e55000e14147878f1707aa34ac5218b90a01f35247e38aaf186e403c79885051bbe3c3c1ea8f16a0f341e47674f0f96de29e467784d718d6174c8928c809fe32d6c5b7912b1f163f0476c8a31215e324c81e83af1a02341c2c78d5319d63e4c75b8ddd224e3acc7898eb91fe227cc509903d075e2dbc53c8cef09ae249c5da91451e2e34a42e98c431902395459d8f0e9fe33fc45f08f209e1f36cc2824ed9a07a0ebc6808d070b1e354c67582e10d6e449c8028eb9124e45146944fc196de44ac7c58b5b192629e481e83af1a02341c2c78d5319de377475d8f1b14663f0483c8ed913e637746498b5b1d763c6c42f903d075e3404683858f1aa633ac7c98eb7141a042c7878ddd19262d6c75d8f1b021628344f9885f207a0ebc6808d070b1e354c894900313d642d46ee8c9316b63aec78d903d075e3404683858f1aa6217c506810b200633ac7c98a189e1f3acc80190051e1e2f847904f0fa01e3fc483b86a49db33b6478790c71a6e364c5548bb305dd431e7878a3316de29e467790791db227cc81e83af1a02341c2c78d5319d6135c8638f0f14662dbc53c8cef20f23b644f9903d075e3404683858f1aa633ac7c98a9f1aee424c71690431e12377c6958c1716121cf4561917d194e0114705509394663b645ad903d075e3404683858f1aa6424c61a8c4f186a3ae48d587b3170d313e7e38d2b1bbd424e6868ce1191e3c1c6ef8aa91a5630ac84950c799022cec61f90c71466298c62a903d075e3404683858f1aa633ac6278e2d208632744bb8e96a18f431c5b68aa9185630d48494b6d9caa1a942828cd323720a645c88b6d0e7a2a127e0cddd19262d6c75d8f1b10be2dbc8958f8b14c640f41d78d011a0e163c6a98ecf13e63f0464b9129087a3ecc1778dbd141227ac85a8eee992f40f46ee8c9316b63aec78d8c9714663b6469b8fc110be298c1d78d011a0e163c6a98ceb1f263dfc5ea8c2b186a3eb48498a189eff28cc76c89f316b62fb481e83af1a02341c2c78d5319d63e4c6958ddf191e3c247e38ce115523dfc75c8cfb1a1a25dc58190369c5b2fb47bf8aa89e1f28cc5b78a7919de41e476c885f16b63c3c78890af192640f41d78d011a0e163c6a98ceb1f263adc6ee8ebb224e3acc78990051d720b2c554884d176206240948f4b1c5a31b45568d4f1e3e2a4c893903d075e3404683858f1aa633ac7c98eb715aa2b4c83b89f5172a15dc16c90010e7a32f473a918f19f52a4e5c8873d15262d6c788903d231e34da549cb87188634a44ed8bb9152546ae7878f11207a0ebc5b78a7919de135c6218c3f1a5232040078bbf1525424e5318bed207a0ebc6808d070b1e3dfc5db8b8f2126333a69bc3af1a0231a424286b70fb633ec69b8d291bfa46ac5dc881b17c62aa44268b789a5727cc5b78a7919de2c2439e90671f1a35dc4b1917d1d4d40de81b8a5f1a553b664f9903d075e3404683858f1aa633ac61b900f0d4a3b647988b90992f3f046ee8c9316b63aec78d8a63192e362c8b682ef1766431a8b6cddd19262d6c75d8f1b1b1627cc81e83af1a02341c2c78d5320e22aa48ab916d1b25431e81e83af1a02341c2c78d531e96431c7794fc193e637746498b5b1d763c6c51990af14f240f41d78d011a0e163c6a98ceb1f263adc8938eb31d723c4c7e090af1e262dbc8938eb91bba324c53c903d075e3404683858f1aa633ac7c98eb71d6627cc5ad8cef09ae12145278b3b167210e48dc4b39987e25dc2428ddd192640f41d78d011a0e163c6a98ceb1f263adc75989f30ab614145428e551e962f547904a4f9aee32045278a89200a2ce45d88e551e961a946698cbc9f8333ec7e08c5d167630fc54d9091059628cc81e83af1a02341c2c78d5319d63184365873d1ab22e444568f53070a336a848cd8b17222c248338c6905c24014554909115f93f068578f1316de449c75c8b5b1e2229e467784d71aee32045448b39231e1ecc5c34d8b90be298c5068245087a38046c58fb2a31f449c75c903d075e3404683858f1aa633ac63482e10d6e40146948bb9231d2e1e4f98b6f1caa1a946698ea712c63e32789cddd192640f41d78d011a0e163c6a98ceb1f263adc7598c37186a40145d88f4a953741dc14c8fd2992740f41d78d011a0e163c6a98ceb143e324a767ca8719363d5c26b8b6f14f233bc6cd912b1f163b3c54d8a1d0f5a3df45f28b6f22563e2c5ad8f13207a0ebc6808d070b1e354c6758f931d6e37745488a9717be2cec89b8b871f823bac83e8b5a9dd7449c7598f4b19f62c0c57989771c160b6466c89f51a8e2e34426818917720aa47274b8797be2a5c5b7912b1f162d6c5b78bf31f1a2cec81e83af1a02341c2c78d5319d62fe47a58eb919f62c0c12689771c160b642ad8cd91b6634a44ed8b871772351c8024a9b98ba2a6c7c28c6b17ca298c857903d075e3404683858f1aa6449c75c8d291dd62d6c3c490c29dd733ec7758977074632f466985771cdd3bae7a582c51a4d3b3e64d84d716de29e46778d9b22563e2c5ad8f0f1e22377475d8f1b1d9e2a5c5ef8eeb173e2f7c3d68f831f02)))) (q (q (q (ReplayFast.packedGroup 6 0x2bcc6bb8f8d12c6222c5ae8a0d22f6367c6ac8c6110de33fa5aecbf9207a0ebc6808cfb15e6308c8738b5d001a334c83b8ea7083a3efa5aecb0716b92f76779834b17ba3a147968c6903823e2c6fe897708da33fe67f8ea69e332a245b7912b1462174c7df8f1915da26ec7c54bdf858a2fa45308fb0a1870b145f490c3025e349a62eca7918ba2f7c81e83af1a022fe467d8c2321ce379461190e720d631c45bb4de5a07a0ebc83582c517f23ae46948b6f1f1a3404683858f1aa63d2c5838de50e0a41ac6388b3b185a2a147798beb055242e46c38f951662192c75282d917723bc481e83af1a02341c2c78d5319d639446d585fd1ad542e659d8c3b2171379661190e716de44ac8358a7918ba2f7c81e83af1a020b145fc8cfb15023ae46f28f8b1e2231c4683858f1aa633ac7c9813116ee41746948bf305b2215489d8ff917723d2c4fa8a851719379683582c518463794873903d075e3404683858f1aa630b47a54de594f241ac6388c5d17be40f41d78d0117f233ec4bb8de520ba0b646b08c44a0d72a1c53c8c5d17be40f41d78d0120d6449c75c8cfb15e6326c6948b7796ee2cec09885fb1471326e64d8bf513b638c251cd05d19a63f4a835cc2321cd326e5b78a7918ba308c81e83af1a02341c895812f0d9a326c7c5906b14723a3c6a68d9d155e30a46198cdf191a2e3a51ccb6f14f23174366912b19363e2c83589a7025e2f7c51c8a6117d23ec2747d03d075e3404683858f1aa63a3c6168c2f191a3f8251cd03d075e34045fc8cfb15e6308c81e83af1a02341c2c78d5319d63e4c51c8c8f216e3c246708a851a1928e66f28ef315e62fe475c903d075e3404683858f1aa62a146868c45001a334c82e841d00c6377c6ac8a3923512a165838d4719b20b6465e506b97d641aa64dcbf90d9a04bc53c8c5d17be308c81e83af1a02341c75c8cfb19362a1468b8c8d1d1e36748d08aae993729e462e8bdf207a0ebc6808cfb12ee2bcc6f2905d05b235846224a85983225dc5798b3b184640f41d78d01150a2f5453c8b3b18ba40f41d78d011a0e163c6a9905d185a30bc2ad8d0d1b6633846948f0705522fd45554a859a9a2e3c542855b08723fa26f2cc2321cd3c665f88f1895f32be46f24a419c7629047254d15960a37ea611cc231a2a326c4f98b6f14f233bc83c90bb16b642bc649903d075e3404683858f1aa633ac6ee8ebb09ae3d5c78b8f571a2a2dbc53c8cef20f242ec5ad8ebb236241e414e885f1466023c68a8c9b13e62dbc53c8cef217640f41d78d011a0e163c6a98ceb152e41542fb8b3b18d238e46fa8c611dea41e46308c9b152e2a844f98c6f16de40f41d78c731d4e3e342ad888303da44946968d03194a3cd46d6845b1666385421f83d10626317c69a8e5d22613bd677a8c771b5a1a942828cd3224a382c58483d1172146c678f8bf723613c5e78d8a1304523c5c8a28bd1176a2eec8d89005224e3c4c6408eb9187e34a40908e550a0a17ec8924c2396de29e4677907921762d6c6498ddd1d763ca46118f1a9a2b326c4f98b6f14f233bc83c90bb16b642bc649903d075e3404683858f1aa633ac6ee8ebb09ae31ac31587d312b6320478f8f1b167630fc68a912501ee17dc5198f29053a451c2ad850502520bbc6348e551b5a36f460b8f1318ee28447128e0118e63a9457b8b091f9a2e4264dcb6f14f233bc83c90bb16b6298c5f68c931bba3aec26b8d9b19362f940948f231e4e2b3478d885f053a43f44f48bc314223df4727862b0fa63c7c8a385f70cf2376a727d07916de29e467790bb09ae366c6498c9b17ca0a747be8a11178627a442f8f57011e04a47938f2316b6298c5f68e4f20aa17dc33c8ddaa1fb41e46ee8c9316b63aec5668f1b053a2dbc53c8cef2176326c09484d71b3640f41d78d011a0e163c6a98ceb1f263adc75982cb21fa2dbc8938eb9207a0ebc83c8a7919de42ec6498c9b1eae37745ad8ebb159a3c6c7c28d291a02341c2c78d5319d63e4c75b8eb305960a7409484d71b36301c6a0862b0fa63c7c8a38bdf226d35065b78a7919de41e485d8c9319362d6c75d8d4116de449c75c903d075e41e453c8cef2176324c64d8f571bba2d6c75d8acd1e363e146948c071a02341c2c78d5319d63e4c75b8eb305960a74047812909ae366c5ef913720a943f68028189010243f48a38c5d1e3e1f4c8a44ddb950e2fcc1b38e311bb63c543078bc91c4a0e2c2328deb1f7243f2727cb6f14f233bc75d8d409efb3d5c04787ad1efa29e45db80811c9e451c52287d31c91350662e91491e3d44de89b90fd19f631a47a58c4915e6262c5818c331a8239c27c2c29d011e135c5b78a7919de366c85d84831f0a215482a8c5c959b2dbc53c8cef20f242ec6498c9b1eae135c6cd8b5b207a0ebc6808d070b1e354c6758ebb1462284c4ad8229228a3c5c5e88bc1176a46c4802912719023c7c75c8c3b16762f7c89b8d2919f63d2c5bb888b15e6262c6068b0318663e543538d3f211a3c043ef8acd1fa239c477e87c5028a2aec688507999262dbc53c8cef20f22dbc8958f8b1f82284c50e8b5b14c640f41d78d011a0e163c53c8cef1d76135c4f98ed91fe22eec8078be31ef6249c78b8c6b0ba63c3c6408f1f0d8a156c3f7850516962cec61f8dff1b5a39548cd82ef165a30ac61a8bb31ab62c845c78553197e) (ReplayFast.packedGroup 6 0x37dc4654b89988a0ebc6808d070b1e354c6758b4d16a23d546928bf11711352e4c58c33168a2d0c31688591cfa352c7ca4df194c22d345a88f5502662d145a18fc31f5e31c4868862d1cf93d0658f8f411f513f1e5308b4d16a23d540998fc718523d1462283af1a0232fc6a48cfb168a2d0c3168df1185232fc6a48b49168a1a9400385051b5e347c79d8f4319322e0c7438c2120ee31245658efb1f4244e45828e94a27331141d78d011a0e163c6a98ceb21a629847a28cfb1d722d345a88f5502661b3c5c88a0d227235ec5e78da7179a31c40b28e611cca316462b8ed31a16153c76b4da79f8605f46d3907e9af72d345a88f550d9e31141d78eb91e8a340467d8a0d227204cc5a3904f18fe41fc63890331cca0c4c6bd4fa198422d447d04fc7a1a22fa41628d269bbb2d145a18df09f972b1c7e54d4596862d1c6ee8d449e8b35547a28c45075e352475c8d29169a2d447e390d1186e2d145a18c07024239ec6f84d559aaa32fc8a08bac9cf72d0c5a38505193235141898e7a96cb31141d78d011a0e163c6a98f4a9f8f2d345a8915f1ea93d165a68b511eaa40cc7a28fc722fe2d345a88b6521a230dc62283af1a0224142948b4d16a23d5414184831c26341c2c78d5319d63e4c75b8a1b16ca43441f480c7168a2d0c7208e3f18e22c0c5fd8ff91ad6289c6b68eb31d7222b472b8d5922961a927a2cc45075e34045a68b511eaa341c2c78d53206a18647a54b65969a2d448af8f549f8f2d345a88f551f8e0b848af90d09f8f2d345a88f551f8e457c86850c39a0e163c6a98ceb1f263adc8cb90c294a331141d78d011a9a42dc6728a509feb2d345a890d11eaa25fc6e490e298eb377c63a90611722400456a8b94a1c72f9453590e3147e3fd272fc9f514862e4485890e29f8f3f1c61b8e5f16122d9461b8b4516861f2c5808df10d4a001c6d78cf51bc63a545658f4496cb30dc62283af1a02462c5b286a5000e33d45c9913519ca341c6a6858f1aa63d2c30c91649cbf2d145a18df1188a0ebc6808b4d16a23d5436786a5000e41dc610907f1726341c2c78d5319d62e4462e8db8a26b44d45648e5e96cb30dc5a28b431be144d66d78bfd1d2b2aec55e8e949f8f2d345a88f551f8e44828c5cb451686462a7e3cc45075e3f1c5e08b4d16a244d48688bbf16ca3ae46948b43168e39e461b8b4516863de40814e798a3e39e27bccf791be144d65a68b5122be3d525b2cb651a9232fc67291351a423f1e5a68b511eaa0b848af90d096cb2d345a891031ea943d65a68b5122be3d528c5cb572316275a6e4cb4d16a2434487a8dc8a36f333c6a683d521452e8e7298a3b1c953ff66428c8094ef0c4c53b4bd3984625fc6748b69183632126d3c36721d946e680c91b920e93b9e5a58b511911296e59e863f1c152fb653c8aa917c62fb452d8ee71b4e2f4c0e78ffc99df2e8c6774a99953233ba6e4cdc919dd405653c9014a1a343446774c8994f232226a8cd5119dd32066408cee99d329e46744f1f94f23c7a80bd01719dd2da653c8b68a25b01f48964fcf88ee15dc7e74bf5987e2d0421c8fd297532fd45d450e397ca29ac7da50558bee41543e98e5297e3174c5f890e29ad32b1c77f501999de40646b48ce31bad3a468048e91236d41d653c907499df29e43468cee9eab29e47aa51a7941a469a827ca65209d33264918fc89917322c6648fc716c9376666c8bdf8822399251fca3f1f692bce61b81211ca9430e7598ab91a1528fe51f8fac97f337045ca4ddd895239ea649cce1191e2dfe8a08b7e9c6f282c0dc8e369963126c6584c5d941a09146cf4d778a7a36b2554cc2312fe2aa28b0cce5184604cc6a991609f5f308c0998a6117d23eba4f9cc2312fe298c5f189271db62a9c7da4b6f985603f472b4df795b62b646fb4c2195b62b645fe4abf957e2aec77f4da5a07a084482182a917d62ee46d24b3b8f662cec61d8e0b22e60b646108f46988b2c7c6cdcc871f192e8e5d18bb92115439e81e8a7922be35a46438ce319de40646eb508799c2323c5284c7595b62b6463a4d399bae34e48438c849e57170c6438f8ca147308c4bf90a297b32f640e78f2a9f3b30fc5a5859b064a44947ce8505165a395a611cc2321ce366c6188c451b3630c45b78b0713e600344eb8cd31a0635dc59d8c3f1d4a395c5968f8c9aef366c0068cd316de2c1c4f98a7919de35dc7c68963167a3a926cdc4d716de29e46778d9b18ba32045f88a891aee308c649903d075e3404683858f1aa633ac7c98eb71bba2fe487390c316de29e46778d77160e2dbc7c68963049a2cf475282d91ac2458a861cf4b14c22fa41628f8d218633ec5798bdf113e04bc6ec8f87192238c402b8eb313b605f45f78ef317923c8c4b18c2321ce2c1c649903d075e3404683858f1bba3aec5da8f1b1466062472c8a8d19ca333c4688c251f4e00346698b3d1d493bce7798e9314263c6451b8df297df135c5b78a7919de31746408bf122560b145448bdf025e38c462b8ddd192640f41d78d011a0e163c6a98ceb1f263adc6488eb31f0e16fc44f8bf914c2430c67d8af31aee3e344b18be9149a3ae45f78f1d1fba2f745fc8eb9207a0ebc5b784d714f233bc62e8c8117e20b145448bdf025e38c44ed8d291bba324c6808d070b1e354c6758f931d6e32447598c571bb2015c53090c319f6)) (q (ReplayFast.packedGroup 6 0x38866119007211631ec5d88dec9fcf2d2461a8c0d1cae14f43bf8f0518763f9a769c35b2079430e487903c9eab179c81e4b51850640f25a6c7432079421e212903c9f8f031c81e4c4592fe40f2611c133207939c6108903c95971b3c81e4ac995922b2c738503da07a0ebc6808d070b1e354c6118db919252ede0988e0a96cb30c46fd4b4996922d945db8c45075e3404683858f1aa6284c7e38db9210d3f1e5db8fc7176a2d345a88f5502662ec476990c29f8f3f1c62283af1a02341c2c78d5319d640125a4cb49188a0ebc6808d070b1e354c7108db916fd2d265db8b491a92284c5288bb5169a2d447aa897f1ff92d267e38c45075e3404683858f1aa633ac8024ffd924e2f8c53189f31bfe3ff26a4cbb7146230345858c2d1a922d2434c916296933f1c5a48b4318163c026a4cd49176e3f1c62283af1a02341c2c78d5319d62d345a88f551d8e2f045648c6522fe43148024d499a923552632cc6515fe30b45db8a3119c231141d78d011a0e163c6a98ceb168e147c67b8bb71462338462283af1a02341c2c78d5319d63e4c75b8b4d16a231d456282f71b6e434c81f8b95157a3a640d88ca316ae43d48684cf799f622841d18cf710da119c64c8daf1ac21b146c68eb115de2e4432590f29b6f3084846800d13be36dc57591829d8f2bfc6168b0b181a2d245a18f491d8e119c5a18b47191e2d0c5a380450c9e3a02647cb7b131e0e6c7404bb79f8e31141d78d011a0e163c6a98ceb200a31141d78d011a0e163c6a990871b722d345a88f5502662edc8438ce5188a0ebc6808c8f1a9a32fc6a48eb91a0e163c6a98ceb169a2d447aa8283018e084457f904b2186417c0c48dc719f6462c84e80e322fe442462283af1a02341c2c78d5319d6412c82f908719ca32fc6a48dc719f62d345a88f550422430c6478d4d15fe462c84e80e322fe30b46068dab0d6e457c8684dab96162d245a18dab17823d242338d44a21334a45dc9089120a44245e78beb1ac643440dc87db1c7e12b46fe4bb79a1a2ec48618bb714223b4e1b38ed29b8f31141d78d011a0e163c6a98ceb1f263adc670904b18ea2b1482f90c30312421c6728c8f1a9a2bfc6068b0b197e352475c849b0c96371c71b8d29051a2f7a825d08719ca31141d78d01191e35346168c0d161632fc6a48eb919c2341c2c78d5319d62d345a88f5516922d0c5db9123142240cc67d8ed31a52315c8258b4d16a23d5462283af210e339465f8d491a02448c67d8c8f1a9a126c57f8b9aa097377c825900b1812248c5058cd097bf2cf42988f4717bd2e6e59e8c0d16162b143258b9b172d323e8438c45075e3404683858f1aa636e46758aa920bd38de6e39108a3172d445a68c6907b2462c868510996a22d345dc8dab055243448c5cc31231536ae5a68b511eaa08446d58bd517d6462c8684dc7969a2d447aa8211188a0ebc6348dc701c645fc1d184851a5243445dc910894172d345a88f55042231a42b18dab17d64342670cfc719c231141d78d011a0e163c6a98ceb200933868438ce1188a0ebc6808d070b1e354c6758b4d16a23d54367905f176a282c2fe8edb1c6e29946dc4ce1969a2d447aa86cf0a4233846478a0d22b9323e62283af1a02341c2c78d531b7133866708c8f16fd430e62283af1a02430a5ecca6b17b13f1e7e38ce1191e2dfa617cc2f1a293f1e62283af1a02341c2c78d531b7233947e38c45075e3404683858f1902333c7a28cbf1a9233ec5818d4b1b9235342988a849f8f31141d78d0119ca341c2c78d531a1a3f1c62283af1a02341c2c78d531a1a29847a28ce5197e352467d8ceb169a2d447aa897f02662d245a28b43061a1e548b08c2920a230a47a28c45075e340465f8d4919f61e5475c8b4d16a23d540998e7d14c22d345a88f5502662d145a18b1f189a3ea47e18faf1eda31c468d90d09cfb39f40be8ddd185231141d78b4d16a23d545a48b45000e141479d907f19323a1c81987fd1a8a34a26eecddd21a22fa41628c7e9cfb2c2c6148a61169a2d447aa813316922d145a18fc31f5e31c48688e7d000e141479d8d611d0e1ff47808af516ad41466a6905117c22a2c6268c71058a434473e86a5000e308483b8f3b17222e0c8588ed49f8f458465f8d491f8e31346148f45188a0ebc6808cfb1e82001c6f84dc9969a2d447aa897f1b9241c2640cf45188a0ebc6808cbf1a9233ec6408b031a9532067a28c45075e340465f8d4919f6262c6198b4d16a243445818c811e8a31141d78d01197e352467d898b1dc23d1462283af1a0232fc6a48cfb1ae61e7c5d5898b1866341c2c78d5319d634fc3ef800d1afe40845c88ff51a9a36dc3238de29aff34fc00683591afe1a9c7a28c45075e340465f8d4919f635cc5d58c331a0e163c6a98ceb16922d147438acb1df62b545c88ff51c1a3532770c5311dc132068bf8c0d188a0ebc6808b4d16a23d544bf8b4916862b8c6408c85183635345858531167a3e543538f01157e2b2477d4d73931630cc56d8ad90f8635cc5fe87de97573d1462283af1a0232fc6a48cfb131630cc683858f169a2d447aa897f1602352c8688bab16163d1462283af1a0232fc6a48cfb1602262c60690f3158a2cf45cd4bab9a9a298c5f28dc9183628fc8388c85199e32045d58b4d16a23d544bf8c1b190a2b8c6404baba2fe2eac5c487c31ae6) (ReplayFast.packedGroup 6 0x41a60be8fc29fab358c5dc900498fb1fdc63e4bf799c2341c645858f1f3a35345fb8d9b18762d0461f8fe91faa3f4c7eb86a70a0a0fc46708d5319d63e4c75b8e570efe2cd4667906913ea30848cb8ced1a1629c47a58c0d1e922f048904d0b9a16461c6498ceb1b0e36e45808c5d1d8d461e7a58a67230d2fde6cd8a9919c2341c2c78d531f3a35341f88ceb200e41d45fb8b771e962cf4852900912c62c0c75282d91ac227d46728c4b14ad33966498ce5197e163c6a98ceb1b7240144f991631b392dde30c8fba977f2efc0d68b2b97f6358a7cbcf9516563e5a815c8d12055410675b9041075e340476d5041946241045bb8c2100192dde5118b7719ce28c48208de71d6e3e4c675906f160e2e725bbca23146241045bb8de71d6e3e4c675906f1aa6163c6c89019160e3e9473f8b0716822bbc6fd800d19a643744488e011c1543767ce8dca9cff1a648b18dfb1bda30946878e7f17493e9675b8f931bce33ac8378a3120822ddc5838b411f4a2bbc75b8f931bce33ac8378b071bf61a64518908d20812bbe60c84391fd13e9634c86c51f4a2bbc86e4d9198623e746e58f2b090a36446738c3f16fe311c57c85049b2330c46c889d71ac2340c72a8d7718823b226f3cde71a020ebc511904714b232248aa8fcf19b9455649390ea9f9f28c48208b771842379c68083af144629646738eb71f26411c7e78d0f17e2406252ccb771bce34041d78a23208e3adc7c98a3120822d2c6108bf517a6343a6f3ceb71bce33ac7c94de79aa6341c2c74edb9a0e163c6a98ceb1f252dde75b8b771f263b6c1d790091446411c80a822912b6379c6874edb9d6e3e4c6758d530b1e34046834fb39f6a3ecc5e78bcd01ee3ff40568edb14b23bb25bbceb716ee45548378d530b1e341c68083af2012354c2c78d071a020ebc6cd8a231d6e3e4c5189041225a33747ce8dcb1842290c16c8e9b20322a5483a8b41160e38045db4b7799d63e4a6bacb071c193a6e352800d0c5a458c74d8ded1aea2e928bfcd01075e2a54679917f20ea348c6388b76a2ab3adc6878f92957b2af455d915495932b2475f4dd99176193c6ec4cf799f63954352850519a62d946cd4b4791c23ff26eccdd91f2933866728c929aab348c645505581c641527e5c75d1f9543165438bf70c563bb282aca9501023ff44709054a16734041d78c69090a158c859517f97e62ea2632c0231ff92b6667d8de897f330b45838b3d19562d9475286a71662361a56dcb070b3632ac7054f9d9f3a30c48af90189f3b439c67d8d9b160e2cf47ce8cab21cd3e767528e0b16ca258c2928f9d153142ce80490b31a453b1e7638adb15b22fe2763cb9115aa2b4c5fc4c0b97ee2b92657cac5195d3c066e5858e945b163c6a98cea9e432f8479051198f662cf467d91191b5a2a642828439224933ee1f88d9a9e5328a482390151e5129e67ce8ce696cb0fc459e8e0b1d4a166c4b191251e0932ae6698caa988f311c5b24e018e16366a5d4c36721d93a465f482c518fd2d461268d9a95f71d8457d4b4982de366a4f9caa920be284c5da89f2974718646f64c45a0322f4c0118ee69f8b366c5fa853d153127fe83790711749308e61189ff1f892f666228bd8a1c731148714e5f988a397a861d0c317452f4e5a48bd2a0ab430c82a4a41a186290275cceb916a23a4251fcc45147d413e611904e9da73b4c5d44acb959638028d3cacb234d31765658c5c9f63308c7d8512da25a40f263fcc2318fd2aae7698aaaa0e33114838502b984640aa591cb2320793fe65a88ff89c5331147144c1b988a306a794cc451e5143a6874903c96372c6c81e50b396a242ca679cb5119e529c6538903ca1db43b481e4e1d9c3a40f281ad0352079457e8af903c95072a0c81e5103a20640f273fcc231cfd461e611918695cb2b9481e502d988a40b28d2d1a5207939368618e4c9dd33ba481e4b5f95962d7a84ccc452131454e565915299972b2c665515b9596456a5d8cc23176140565a49014a243448481e4de7988a29e46f35123a24640f2844ce7121113b066228ec0a14b429481e4afb95962bea571cae32079365e6cb903ca1b3436481e513fa27e40f284ece712139450e6229142a1d743ac81e4c89969232226cfcacb1b3d35d66118d74a06740cc81e4fdf9fbe40f276dcedb207934a66948eb898fb311463e4dff988a37fa765cb491d953c165a48f049d932d247644f0396923c0a7bbcb491eed322e67d8c8a99d32d2467450539ce2414a776ceed20792da65a48b689ba3308c6e84d3da18634f2711cc231f893f0e6118fc29a4f308c6934fb7988a3eda7dacc451f693ece6228fb29d172b2c7454fc798463ec2742ce711d093a0e7698e829f5b31147d65087a10e12f26b1cb511ac5394e8618e529c97430c7254e49a1863922709cb511c2539167698e449c873b4c7214e3f9f8e38fa71dd0c31c7538d67e38e349c4f2b2c7134b4d969a388a805d00b14592fc65a4903d18f22f4c773802317e132a67f28ca899932d445e78bcd1ac53d767ae903c9d733ae46454ffd96923ff4895516b988a45aa7d5cc451f563ecc5f28cc91f160cbc296901699932d245b4912aa017288c514900a98132b1c6048cc89ad330e47f28b3d1ad12d0e881903c9ffb33a4528cee7190935266eb8d5319d641ca77dcad515a63bea5bfcc3f1ca9))) (q (q (ReplayFast.packedGroup 6 0x22845a4828d0746147c5d78acf1b352ebe5a5851f074622841038e6e9fb7348c1548cee943328645d78fda93ff41bc62289fe9697338464990091caa32fc5388b5116962c0c6308b0316a22d2c72a8c0d14e2354c837858f1b9632f416c855b19b235a46a38b991872343c8168c27232213546cd4c6199d636e477f8c611f263adc5128b5f1d8d31866ce8dcb1a8e2bee7c98eb7144a3b1c50688d915f6318277fcb03167a30343538cd91fca0b647528e0b029e3bfc6cd8c3b12c63c1261ccc392256405465e82d913e243147fe8ec71e1229ac25c8be31bfd30e68038dd6969733846498b4b160239546068cbf14e2359c59e8a5b1b7e0b646098c391f2a290c3258dcb0b1e36746a98d4919d636e48958f09207240548a14b4b9602336416c8b5114b53d1e5858ac51fee2dec0064dbf958a18fc7a38dbe9c5f423434c8dfa9dfb3bec55f8e2f1df9395672a8b411696366c6168aff16a242e46c384d516623a9416c8d611e86290c7d18fa69cab2a646cd8c2d15fe2cf45a889631d4a0b646b08dfa9b5b366c6d68e550a7a30fc54c4b2fa0fe0b62753c9271ad529de8028e2120aa375a68fcc7b200e37b45bbca6117d205f45bb4fd597f63f52630cc6120092cce6cd8f2b167a04c48608a99187e2ccc09886a50a0a334c68f8a771d4e2cbc72e4b339b5a2ccc5968ea70ab6220c53b90f099ef2c0c61a8d9b167a33dc65e8131218230fc6698ecaa05b40b48375049838a43a2568ccbf19c13c064f68d01075e29c47808a1e93db287c683858e943f28946a98cea944b289450f905e93e327c44f6907ea08341045684b99a0822e627c8cd890b1e2ae468083af14e2372a6c4ca211aa633aa55ccab91b113f6e7ed8f9096ef0b146e85055a0aa44b46b54c1b9926306c7ce906f1a193186896905e9f3b2fa453082c51a4d3cfe6758d0f183641ba538ca7119f63cfa538ca711aa6163c6838f9d03a62dc46308b77167a334c2bb855b209229c46a9858f1a0e3e740e98b7107d240246d98ecb10fa423c35b90e696ef3a9c05b8d9aa0933e741f49009085e41245388d530b1e341c6918b77167a3cfc63c8b6715422a446738ce30ab6220c8dc8d0318d6366c5fd903516462ca42268ded1fa9338e5388d530b1e341c79f8cfb167a3e740e98b7107d240248cd80b71b352d9e5bb8b671bae338c7fe4b6796ee29c46a9858f1a0e348c8748f9d03a62dc41f49009167a3cfc83a8cfb17ea334c5b38d9a9f3b29c47ce906f1aa6163c6838b771bae2a245518ffd1fb2384c5bb8f3f154641d461f8fd91bae3ff45448cfb167a29c48248f9d20de354c2c78d071a023f5c28285fb1fd13f5e57985fb224a3f5c2ad8f5f1a86366c0c78b6721b62dc463488c50eb62df472990c3043a0a740a69029174638d2709cd23120a14a42418cc91c2634f47258a41143608a455980db1f5a318c52a8a530a06421c5038a2e95472a245518a711aa6163c6838a8921d2348c5bb8a9f19ce3cfc67d8b3d0d6e366c4b18d7719aa466a551d0c520112a265bb904714e23e7483790151fb22a7c5448aa71546316a671ca9f15122a9c5518c5b99ce411c53890491f3a41bc80a90091e7e33ec59e8dd71aa6163c62d8ce312c6466c16c88831a0635dc6348d629fb340245bb8dd720ea338c53d8f3f187e33ec59e8c5b0f663f6421c917317ea3ccc57b8f6719a63dbc5b3919b15822cb43cc911322313cfe8af901898cb05b46324b7794e241247ce906f200e2ddc6f65049a1ce366c581904921ce2c0c61a8d9b11ce3e746068c5b19b23cf479f8f4320f63e5c52184d516622cdc59a8b3d194a314c44c4ca59d4a220c0f68d03194a3cd472b8dad183a30fc7a38a99158a053c14f8e191c2e300474f82e1009a3e6a824c2d920922d9435350499606239c83d8b31209129c667590071bae338c6498ce114e233ac7c98eb7232e28847598f071f3a2a1c0c79081192642247838c3514e233ac7c98eb7232e28847598b3d160633dc6dc8c3f18ba2a64763863f21814206686861916462ddc8409035179e2f5c6a689f71f8e202c6918a5d199e28746158cf6a103420481e508999c2063c5388ceb1f263adc8cb8a211d663c1c7ce8c69143a42246708a1d18d2063c6759007208e3e741f48a1319c23c1c5388ceb18d24274802804d07d2287461a9007208e3e7462d8e4d232e3e4c75b87611d8e1f2c56c4e4d9c9a35345fb901518d62902509cd6b1426256c8d28229146e2caa8d2cce1234a38ec69190151a99422680482e10fb640148448ce1176a28ec829913f2245422682f90891ce22bf2844c1891a9a34046918b7d211212b466481b91c7d448e6918d4c947733845da892714762cae6a68b2b1a4539366808d2316fa120c726509d9f263adc8cb8a21213a3aca50ecc6914e233ac7c98eb7232e28847598f070d6e04848049005213b44b482f80e3213929c66498f0714e234345818d9b143a1a9c66c82d916c928766498ce11e0e366c50e8a711a1a2c0c5a8912313d627b47ce8ceb1f263adc7ca91031606361c5988b3d206644847528d231782156c4418c431a063f9a881cf090f9635348818ec722a635aa50ecdb919253c1e8af90189e133e4c50c8f091e0e28747ed8d2494432884513905ea05b40b45d24d638d6e0b846838dcb1a4620846b18a4313ea3f7c5dc8ba32085) (ReplayFast.packedGroup 6 0x33bc65f9073208e33a475482d919f233d464f8d611d6a3e4c5848cd3185e0c344ff8abd18522b22669cc931f262c245628bf319723ad452e8ded20e6411c6748ea919a615dc6eb8d0d1aa6163c6838a7b19de38040988cbf20323c2482a90091676366c54c828d2106079c5ea4f9399262fcc65c8eb514ba37b4839904719d23aa416c8d611a1a3e4c8378d7519262fcc65c8eb514ba37b4839904719d23aa46698577110634b416c8f3d19de38046018afb1cca40226cdcc9319d23aa44418d2d0ab632e45f98d0d1aa6163c6838d9b19de38040988b3d197e406472e8acf10de348c77b89db05522ee46358d789d53324c5f98d9b1c0204c459e8cbf203232e47058ea9160e258c7148c8494bb324c65c8bf31bda34347008131167a32fc80c8a331d6a402c5218d6b208e0b645f88e0b160e41ba5eacbd50552348a5f9ce0102622cf465f901917d20b145f98e0b14ba349a5f9c8831a5a0b647ce8d530b1e341c6808cbf20320b145f48bf31b3633bc7008131206a38748768d2320fe315c4e9872d159e308c72e900910de11b47118b7116fa27ec4218b4c9f3b324c65f90191f3a36e27c9cf931d6e289465f901920163b1c8238c4521c533be53d8c93197233bc75a8cbf20322fcc6348be9058a38747419035168e324c6778cbf20320b1481a83a31a46341c2c78d531b712d1e8048b471bae29cc53a917718f634046918c23111616948458b7d0d2e3d546334cef992631a47008131197e406465c8cef197e40645f98c6919722b8c8038ded17d20b1470e8aab1a3e34e2803ccbf203232e4803888b14ee402c8bf5007992632e465f90191f3a34346a9858f1a0e34045718c69200e348c6eb848319e6276c7fe8a77199223844cc8ed299df4024262879f07462f546eb8cef1a46341c2c78d531d2234325eacc931b362cf465f8cb922562f54842912b19d232fc80c8bf31b362cf41628b7715563a0c7fe8c85154a258c7ef919b06ce2cba842cd0d210a00346698e0b1d522c1c4b18bd320dd4216649912b197e32e46868ded1aa6163c6838d011a462df4842906f17a631148748ee6a10b2f548428cbf20322fcc5838ba5160e30946fd4ba5974a1c6c7228e4315023f54553907522e630646fd4bd599262cf465f901919722f545f28be91a1a41bc5838e0b05b235846fd4b47997e40644dd8b46a2ff324c65c8cbf20323e746868d530b1e341c5718dd722fe306c7fe4ed39da6189c5be4cbf99c2324c65c8cbf14e240546aa900919f6367483789f71a9a372c6758d0d1b12287c6dc8b330ac6348c2418f931d6e31a43168bbf200a2ec47594cfb99f6324c6708d9b14e23cac6e5858f1aa636e465c8d0d18622cf45838adb1d4a2d9489282d9153235848158fa69d4b2c1c59e8a711e56372c2c78d5319d630c434c85250ab63e9c7058ea520162d8453c4f2b9e562cf40988cab22393cae6188f2b1b5a001c6b08b071bf539964508e65062639ba6aacce11aaa405465f8a712232372c6ce8c311b362cf467d87b321822c1c8338a98a2333cac6aa8d9b167a44626aacc93197229c463482e10fb612146aa8f911e02322c6e58d010b1e2df46a98ceb1a1a3e4c75b8e8514e240cc6aa4e85a00a3acc5f38bb90d2e3a1280acc93197229c480a916b1f8a12146aa8f911e02372c2c78d5319d634347c98eb71e4240cc759516ba02a45ac1708fc4a2d745ac5338a4d1a1e288480a8a711f762a1c53f8a811f8a31a46aa8ff91faa01fc802905f17722fb27e2d01519f62cf46cd9119a2323f145968cd32335355635b84851aa945ae6498cb91d694056538901519d6354c2c78dcb1a0e402465c8ded17c2299c8b58d0f166603dc31690b30ac638846918dd717f642947fe5015a012402c8238dd7202a3ca45b5900b208e40546eb8f931d6e289467d912d0452256c7848d9721b230dc5e88bcd1d8e42947db8b090c7e3ff483a8ab320ce31a47244b6b9ad62dac76090c51ff93b066498cb91d823ad2794d00b208e40546eb8a631e5235ac1148fb298cb2aa47539142997332e46328ce116062d445a591690ab6303465c8d691106340c16c8cd314e22d246e5858f1aa633ac72a8cbf1b3a30d45fa8dad2016290c170907513e6410a632cce11caa32fc5388b491b96367480c8be514c6163c6a98ceb2016411c6228bf1147e35aa65ccc9314e22d246e5858f1aa636e25a4cb4b16922c0c8b48cb918ca2d247ca8c1318323bfc687900b14f6288c67b901916922d2c6068b3d22d245cc6df82d920ea008c72f4a2399263bfc72a906f1b713196649864b19ee406477f8b4916963954581916905b236e4687906f2016397c6328dd699ef2d2c2428cf69dff2d2c77f848519ed3bfe5a48eff1caa288c8238fdb16062d245a59169110632cc6438eed175e2a0480c8bf3208e39544f890e9080e3114121906f19d63f524f8cb03169645a416c89f51732290c4f88b3d1bae39546068ffd20ea3cfc61d8f091b7e0aa47638da51ff228625d7cd23051a2b3a776cce1208e321c80c8bf3150e2c0c5a48b4b22d2220c72a90351fbe315c3b18acf1a4635346228bd31dda3b9a7edcce12032341c6a6858f14c631145f28a3f17e2354c6758d6a943314846b54acf91420e8c28f8ace94472d245118b031a8d288e8058ceb1452288c50c8d530b1e341c80c8fdb1696)) (q (ReplayFast.packedGroup 6 0x3f2a8a0cce120ee45040068d991b7230bc6358edb1d6d31ae56a8ce115a641dc6cc8c05158e3f243ae8c6b1812312c5ca8c2d200228348bb8ce120ee30248198d28a2ef45dc55c817d18ba413c6cf8faf179e2f3446c89d31d7136666cc8edb1d6d36666cc8db9185a2ae45d88fb09b33338483b9033181234a2616cce120ee00346869141185a2bfc6cc514199c242dc8a04a3194623382569cad319c12b5656a8ce19b7233846a68b9914c230345f48e1d157130366a682c519c135366708d4d1a1a303462a8b01147e112c6748f8b141e3e3459e8cd922be36fc6458c130c963e5a51fcc551a1a353451f8db898ab34346708d4d18aa341c2c790e319d2283c6dc8d531d8d438e6a690e31bbd33a6011816d19d128fe6708a6317ca341c2c78a3f1aa633ac6b58bf120e133663d98b3d0d4e336416c8e7722d23aac5938f02a1c73384683858f21c6354c6754d4d9a1a3534670915f19162bfc5858c0d1c5e2cf42988dbe9c5f30b457f8e2f19c2457c6458d070b1e377c6a98a191f6232cc69f800d22c533a65288ce899c336e4683858f1aa633ac6708c3115a236745338be11dd228cc5368fb11a4e31c458d830d1bd129b6536900a946733846838c3115a228cc6ce4ee99732341c2c78d5319d630c45688d9d19c228cc7748f2120d23ec41868c369e433c8455c4ee9991618647744a3397c22e646ef8a33209e2ae2519cddf14663d7261bcc371f7640cc6388d2915e642fc6be4a33946644a45c850719a0e163c6a98ceb160241c46328ccf1f62309c3e58cad1f2e3e32656cd3f195a34bc3ef80131d2933866188d0715a234346ce8ce116d2071c6dc8d070b1e43ac6a98ceb186a2c046188ad11b3a30cc683858f1aa633ac5808c0d158a359c6748be319da450c63e908c9acf3ec46b386a71a7e32b47f286a515e634a48248c8918763b12619d00b1f621f2c6b38d3f195a34bc3ef80131d292da65b48a0f1a0e163c6a98ceb1a1a2c046198ea719b20b6452d4ea79a1a359c7d8900b1b7130ce683858f1aa633ac5808a6d1f6230cc3e58d671a7e32b469787df00263a52536ca6d17c63a9c6ff90171f693a9e4268ea69d2b3a5480d8ebea01733b4805508d838a2942875d0eb11ce3e32875cdb921d633ac683858f1aa543ae5808d0718622b446ce90eb186a33b47d887cb1ace1a9c69f908d0fbe1a9481c91751f1543ae8758d070b1e428c6678c351602303483d86a71a7e42343528c411e061dfc72b8c1d188632ec6948a83191541ee683858f2146333c580907b09aa3e32875ca5b05b233646b38fb12017402c5318be31552450c6ff8d6b21d644b43798f1f0b4d45d6170917499db2aa47534ce19a1a33845b48a0f1a0e163c6a98c311a1a3b1c6dc4ce19a1a33846dc4ddf9732341c2c78ddf19da41847f54ce19732341c6188ad11b3a163c670885919162cfc6a98cea99c330d45cc8d0715a236742c78d5319d6338459f8c8b14f62c0c65e82d90ab6336478184d51b0d3b1e5cc8d0715a236746758ec7167e322c5818cbd05b233645218d4714323ec259fcec7048a31745068acb15723d767ae8d6a988342346208b3f16de3bf461d8f0499c3341c5688d9d0b1e3b1c6678ce117b235aa80bc1c5202d30c65cc8d070b1e354c6758c311b722f9c63890690c323ec46458131160e2cf470582d91ac238325f3cb991dd22f9c6458fb1150e2b146584a87950e3b1c5348a0d1f863f1c5e78fdf1752274c4fd4b1b8c32322a834cb1b20d136e6683858f1aa636e258dca11163541a65d88ab896370d9c58d4ee994c23ba48348ab897cf2f9c63f49fb957227ec7134c319732341c2c78d5319d634346168aff181a30c47a38c71185a2bfc7178b991a0e163c6a98a651432322c7d88d471a7e00348b14f479d8e2cf47a34c319732341c2c78c311aa633ac6868aff181a2c2c7978c2d15fe38bc5cc8d070b1e354c5b48c0d1616299450c8c8b1f62262c81a8f8d1a5205bc7cb888b0d4e34fc6978dd9157e1f7c5644f2f9d8e2b147978c8b206a2b946058d2917ae35445a085fb16f63f4a797cac5185a2bfc7178b690c96126c81a8f8d1a5205bc7cb828d06b233646568f2f0822004c70f8f991c3530c66868c311fee239c7bb91629fef2fe47fb4c319732341c2c78c3115fe38bc6768ddf1a02341c2c78c3115fe38bc6768ddf16ae3ec46a98a189a03322c6a98a649977216465d4edb9a023b6a763c9ed1d8d33866708d01236d28566808a14a2cb459464950b79a0242da6a6cd011a9a33828bbcd0122ed34a65388d289b8327b46e04d079a02341a645cd0119152ae655c89ed1d65333e6678ce09b7336e46494a65992627b455c8ceb1b72299462e8eb31686332c6b54a1999d6286464989ed157236e45328ceb141a2e64745915b156132ee606864b093632ec7ca86a706b233646548a7b1e5e104470f8f031f3321bc7cc4d0d9a02324c683858f1aa634327fbcc311eee3fda50cc5fd14313e2e8958f8a9eef29ec7bb800c9f633404683858f1f623c225abc8591a8e34fc0068b569f63354c6754af398862bca654c64f19513ba67748bcd1f6127b668089ec95732ae4680cd0114e30ebc6498a7117e6372c2c78d5319723e746864be997d205f46e84bf399722fcc6f68a5d201627d482382d91d5233a252ecc9314ba32e45f98ded1a1a) (ReplayFast.packedGroup 3 0x36e45188aa91a1a3ec45ca8d070b1e2c246a98a5b16ea31c48b29140972b28545ca4a5b9df6296a686cd0d213245025bacad516e92aa655491409df73bec2ad4ad59df6277a5cacad517293bee77d8ce09a1b34345f091409a1b45046708efb13be36e46869077158e28c45548fb1180a2b4c58087cb195e3f22569cce115a62b548a08f651b7228c45548fb11f96343442f8a2914c641dc3528b95142a4104506843d2132042c5658c8b234e3eac5e78bcd17ca274c0dc853115e63ae2518ca311a0e28b46b5504195aa45045ca8a15048a28345659041167e341c5164a1595a628546e0858f203a3ada7e5cce1180a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10002040000002000040040050000004000000460000020040400000400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10002040000002000040040050000004000000460000020040400000400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b128 : plus l z d 128 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ _s 63 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
  exact peel_all [8,34,58,66,77,101,102,106,134,160,162,174,186,205,234,241,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b38,b50,b51,b53,b67,b80,b81,b87,b93,b102,b117,b120,b128]) rfl
